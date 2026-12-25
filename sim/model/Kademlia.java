package mesh.model;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

/**
 * Kademlia over open nodes, with mailboxes.
 *
 * Every node keeps a routing table of open nodes: 64 buckets by XOR distance
 * between hash(node) and hash(me), at most K nodes each. Only open nodes are
 * in tables, because only they can be reached by someone who has not talked
 * to them first. A closed node keeps a table too and uses it for lookups, but
 * is in nobody's table.
 *
 * The mailbox of B is the `replicas` open nodes closest to hash(B), found by
 * an iterative lookup. B looks itself up when it comes online and every hour,
 * greets its mailbox nodes over TCP when it comes online and every 10
 * minutes, and they push to it over that connection. A sender stores the
 * message on B's mailbox nodes and retries until all of them confirm. A
 * mailbox node looks up its recipients every hour and copies their messages to
 * the closest nodes it finds, so messages follow the mailbox as open nodes
 * come and go.
 *
 * Who gets into the table is the `trust` option:
 *
 *   ANYONE      every open node we hear from or hear of, as in Kademlia.
 *   TRANSITIVE  open friends, a new friend's table, and nodes named in a
 *               lookup reply by a node already in the table. Strangers are
 *               answered but not added.
 *   SAMPLES     open friends, and samples friends send us: at introduction,
 *               and then a few random nodes of their table every hour. Each
 *               entry remembers which friend it came from, and one friend
 *               can fill at most PER_FRIEND entries. Nodes named in lookup
 *               replies are used for that lookup and not kept. This is the
 *               idea of Whānau (Lesniewski-Laas and Kaashoek, 2010): an
 *               hourly sample from a friend is one more step of a random walk
 *               over the friend graph, and an adversary with few friends can
 *               put only few nodes into honest tables.
 *
 * Other options:
 *
 *   records  every node tells its friends where its mailbox is, with a record
 *            left in their mailboxes when its mailbox nodes change and every
 *            hour. A sender uses it instead of a lookup. In SAMPLES mode the
 *            record also carries the sample.
 *   handoff  a mailbox node that leaves its open network copies what it holds
 *            to the recipients' mailbox nodes at once, instead of within an
 *            hour.
 *   refill   when a node learns of new open nodes and has fewer than
 *            `replicas` mailbox nodes, or the new ones are closer, it looks
 *            itself up again within a minute instead of within an hour.
 */
final class Kademlia extends Peer {
    enum Trust { ANYONE, TRANSITIVE, SAMPLES, LOCAL }

    record Options(Trust trust, boolean records, boolean handoff, boolean refill) {}

    static final int K = 8;
    static final int ALPHA = 3;
    static final int INTRODUCE = 20; // nodes handed to a new friend
    static final int TIMEOUT_TICKS = 5; // 1 s: a few round trips
    static final int GREET_ROUNDS = 120;
    static final int SELF_LOOKUP_ROUNDS = 720;
    static final int REFILL_ROUNDS = 12;
    static final int REFRESH_ROUNDS = 720;
    static final int PUSH_RETRY_ROUNDS = 3;
    static final int FIRST_RETRY_ROUNDS = 3;
    static final int LONGEST_RETRY_ROUNDS = 720;
    static final int MAX_FAILS = 2;
    static final int RECORD_ROUNDS = 720;
    static final int RECORD_MIN_ROUNDS = 12; // at most one record per minute
    static final int SAMPLE = 4;
    static final int PER_FRIEND = 16;
    static final int NO_FRIEND = -1;

    private static final class Entry {
        long address;
        int fails;
        final int friend; // the friend this entry came through, or NO_FRIEND
        final long since;

        Entry(long address, int friend, long since) {
            this.address = address;
            this.friend = friend;
            this.since = since;
        }
    }

    private enum Purpose { SELF, SEND, REPUBLISH, REFRESH }

    private final class Lookup {
        final int serial;
        final int key;
        final long point;
        final Purpose purpose;
        final Map<Integer, Long> candidates = new HashMap<>();
        final Map<Integer, Integer> asked = new HashMap<>(); // node -> tick
        final Set<Integer> answered = new HashSet<>();
        final Set<Integer> failed = new HashSet<>();

        Lookup(int serial, int key, Purpose purpose) {
            this.serial = serial;
            this.key = key;
            this.point = Mailbox.hash(key);
            this.purpose = purpose;
        }
    }

    /** A message, or our mailbox record, to leave with a friend's mailbox nodes. */
    private static final class Pending {
        final int id; // message id, or -1 for a record
        final int to;
        final int version; // records only
        final long[] addresses; // records only: our mailbox nodes, then the sample
        final int mineCount;
        final Map<Integer, Long> targets = new HashMap<>();
        final Set<Integer> storedOn = new HashSet<>();
        boolean searching;
        int attempts;
        int usedVersion = -1; // the version of the friend's record we last stored by
        int nextTry;

        Pending(int id, int to, int version, long[] addresses, int mineCount) {
            this.id = id;
            this.to = to;
            this.version = version;
            this.addresses = addresses;
            this.mineCount = mineCount;
        }

        boolean isRecord() {
            return id < 0;
        }
    }

    /** A friend's record: where its mailbox is. */
    private record Mailboxes(int version, Map<Integer, Long> nodes) {}

    /** A record kept on a mailbox node until its recipient takes it. */
    private record Stored(int version, int mineCount, long[] addresses) {}

    private final Options options;
    private final int replicas;
    private final int republishRounds;
    private final long myPoint;
    private final Random random;
    private final List<LinkedHashMap<Integer, Entry>> buckets = new ArrayList<>();
    private final Map<Integer, Lookup> lookups = new HashMap<>(); // serial -> active lookup
    private final Set<Integer> friends = new HashSet<>();
    private int nextSerial;
    private long added;
    private boolean open;
    private boolean wasOpen;
    private long myAddress;
    private int tick;

    // As a recipient.
    private final Map<Integer, Long> mine = new LinkedHashMap<>(); // our mailbox nodes
    private final Map<Integer, Integer> greetedAt = new HashMap<>();
    private final Map<Integer, Integer> heardAt = new HashMap<>();
    private int lastGreet = Integer.MIN_VALUE / 2;
    private int lastSelfLookup = Integer.MIN_VALUE / 2;
    private boolean refill;

    // As a sender.
    private final List<Pending> pending = new ArrayList<>();
    private final Map<Integer, Mailboxes> friendMailboxes = new HashMap<>();
    private int myVersion;
    private int lastRecord = Integer.MIN_VALUE / 2;
    private final Set<Integer> announced = new HashSet<>(); // the mailbox nodes in our last record

    // As a mailbox, on open nodes.
    private final Map<Integer, Set<Integer>> stored = new HashMap<>(); // recipient -> message ids
    private final Set<Long> copied = new HashSet<>(); // (item, node) pairs already copied, so a copy goes once
    private final Map<Integer, Map<Integer, Stored>> records = new HashMap<>(); // recipient -> owner -> record
    private final Map<Integer, Long> clientAddress = new HashMap<>();
    private final Map<Integer, Integer> clientSeen = new HashMap<>();
    private int lastRefresh = Integer.MIN_VALUE / 2;
    private int lastRepublish;
    private int lastPush = -1;

    Kademlia(int me, int replicas, int republishRounds, Options options) {
        super(me);
        this.replicas = replicas;
        this.republishRounds = republishRounds;
        this.options = options;
        this.myPoint = Mailbox.hash(me);
        this.random = new Random(me * 7919L + 1);
        for (int i = 0; i < 64; i++) {
            buckets.add(new LinkedHashMap<>());
        }
    }

    // ---- Routing table -------------------------------------------------------

    private LinkedHashMap<Integer, Entry> bucketOf(int node) {
        long distance = Mailbox.hash(node) ^ myPoint;
        return buckets.get(63 - Long.numberOfLeadingZeros(distance));
    }

    private Entry entry(int node) {
        return node == me ? null : bucketOf(node).get(node);
    }

    /** The node just talked to us from this address: it is alive and there. */
    private void heard(long address) {
        int node = Address.node(address);
        Entry e = entry(node);
        if (e == null && options.trust() == Trust.ANYONE) {
            add(address, NO_FRIEND);
            e = entry(node);
        }
        if (e != null && Address.isOpen(address)) {
            e.address = address;
            e.fails = 0;
            LinkedHashMap<Integer, Entry> bucket = bucketOf(node);
            bucket.remove(node);
            bucket.put(node, e);
        }
    }

    /** Adds an open node, learned through a friend (or NO_FRIEND). */
    private void add(long address, int friend) {
        int node = Address.node(address);
        if (node == me || !Address.isOpen(address)) {
            return;
        }
        LinkedHashMap<Integer, Entry> bucket = bucketOf(node);
        Entry e = bucket.get(node);
        if (e != null) {
            if (address > e.address) {
                e.address = address;
            }
            return;
        }
        if (samples() && friend != NO_FRIEND && !makeRoomFor(friend)) {
            return;
        }
        if (bucket.size() >= K) {
            // Keep the old nodes, unless the oldest one has already failed once.
            Iterator<Map.Entry<Integer, Entry>> oldest = bucket.entrySet().iterator();
            Map.Entry<Integer, Entry> head = oldest.next();
            if (head.getValue().fails == 0) {
                return;
            }
            oldest.remove();
        }
        bucket.put(node, new Entry(address, friend, added++));
        if (options.refill() && (mine.size() < replicas || closerThanMine(node))) {
            refill = true;
        }
    }

    /** One friend fills at most PER_FRIEND entries: its oldest failed one goes first, then its oldest. */
    private boolean makeRoomFor(int friend) {
        List<Entry> fromFriend = new ArrayList<>();
        for (LinkedHashMap<Integer, Entry> bucket : buckets) {
            for (Entry e : bucket.values()) {
                if (e.friend == friend) {
                    fromFriend.add(e);
                }
            }
        }
        if (fromFriend.size() < PER_FRIEND) {
            return true;
        }
        fromFriend.sort(Comparator.comparing((Entry e) -> e.fails == 0).thenComparingLong(e -> e.since));
        int node = Address.node(fromFriend.get(0).address);
        bucketOf(node).remove(node);
        return true;
    }

    private boolean closerThanMine(int node) {
        long d = Mailbox.hash(node) ^ myPoint;
        for (int m : mine.keySet()) {
            if (Long.compareUnsigned(d, Mailbox.hash(m) ^ myPoint) < 0) {
                return true;
            }
        }
        return false;
    }

    private void failed(int node) {
        Entry e = entry(node);
        if (e == null) {
            return;
        }
        e.fails++;
        // Only in the open variant can a failed node be replaced by a stranger.
        // Otherwise it is kept and tried after the ones that answer: home and
        // work addresses last for days, and it is likely to come back.
        if (options.trust() == Trust.ANYONE && e.fails >= MAX_FAILS) {
            bucketOf(node).remove(node);
        }
    }

    private boolean samples() {
        return options.trust() == Trust.SAMPLES || options.trust() == Trust.LOCAL;
    }

    private boolean inTable(int node) {
        return entry(node) != null;
    }

    /** Up to `count` table nodes closest to a point, as addresses. */
    private List<Long> closest(long point, int count) {
        // Nodes that answered last time come first, then by distance.
        List<Entry> all = new ArrayList<>();
        for (LinkedHashMap<Integer, Entry> bucket : buckets) {
            all.addAll(bucket.values());
        }
        all.sort(Comparator.comparing((Entry e) -> e.fails > 0)
                .thenComparing(e -> Mailbox.hash(Address.node(e.address)) ^ point, Long::compareUnsigned));
        return all.subList(0, Math.min(count, all.size())).stream().map(e -> e.address).toList();
    }

    private long[] closestArray(long point, int count) {
        List<Long> list = closest(point, count);
        if (open) {
            list = new ArrayList<>(list);
            list.add(myAddress);
        }
        return list.stream().mapToLong(Long::longValue).toArray();
    }

    /** A few random nodes of our table, and ourselves if open. */
    private long[] sample() {
        List<Long> all = new ArrayList<>();
        for (LinkedHashMap<Integer, Entry> bucket : buckets) {
            for (Entry e : bucket.values()) {
                if (e.fails == 0) {
                    all.add(e.address);
                }
            }
        }
        java.util.Collections.shuffle(all, random);
        List<Long> picked = new ArrayList<>(all.subList(0, Math.min(SAMPLE, all.size())));
        if (open) {
            picked.add(myAddress);
        }
        return picked.stream().mapToLong(Long::longValue).toArray();
    }

    // ---- Friends -------------------------------------------------------------

    @Override
    void friendAdded(int friend, long address) {
        friends.add(friend);
        add(address, friend);
    }

    /** A new friend gets the open nodes we know closest to us, and our mailbox nodes. */
    @Override
    Introduction introduction() {
        long[] known = closestArray(myPoint, INTRODUCE);
        long[] boxes = mine.values().stream().mapToLong(Long::longValue).toArray();
        return new Introduction(boxes, known);
    }

    @Override
    void introduced(int friend, Introduction introduction) {
        for (long a : introduction.known()) {
            add(a, friend);
        }
        for (long a : introduction.mailboxes()) {
            add(a, friend);
        }
        if (options.records() && introduction.mailboxes().length > 0) {
            Map<Integer, Long> nodes = new LinkedHashMap<>();
            for (long a : introduction.mailboxes()) {
                nodes.put(Address.node(a), a);
            }
            friendMailboxes.put(friend, new Mailboxes(0, nodes));
        }
    }

    @Override
    void messageWritten(int id, int to) {
        pending.add(new Pending(id, to, 0, Payload.NO_ADDRESSES, 0));
    }

    // ---- Each tick -----------------------------------------------------------

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        tick = context.tick();
        wasOpen = open;
        open = context.nat() == Nat.OPEN;
        myAddress = context.address();
        boolean cameOnline = context.justOnline() || context.newSession();
        for (Packet p : inbox) {
            handle(round, p, outbox);
        }
        boolean selfDue = cameOnline || round - lastSelfLookup >= SELF_LOOKUP_ROUNDS;
        if (refill && round - lastSelfLookup >= REFILL_ROUNDS) {
            selfDue = true;
        }
        if (selfDue) {
            refill = false;
            lastSelfLookup = round;
            start(me, Purpose.SELF, round, outbox);
        }
        greet(round, cameOnline, outbox);
        if (options.handoff() && wasOpen && !open) {
            handOff(round, outbox);
        }
        if (open) {
            if (round - lastRefresh >= REFRESH_ROUNDS) {
                lastRefresh = round;
                start(random.nextInt(), Purpose.REFRESH, round, outbox);
            }
            republish(round, outbox);
            pushAgain(round, outbox);
        }
        for (Lookup l : new ArrayList<>(lookups.values())) {
            advance(l, round, outbox);
        }
        if (options.records()) {
            announce(round);
        }
        sendPending(round, outbox);
    }

    private void handle(int round, Packet p, Outbox outbox) {
        int sender = Address.node(p.from());
        Payload in = p.payload();
        heard(p.from());
        heardAt.put(sender, tick);
        switch (in.type()) {
            case FIND -> outbox.send(p.from(), new Payload(Payload.Type.FOUND,
                    closestArray(Mailbox.hash(in.recipients()[0]), K), Payload.NO_MESSAGES, in.recipients()));
            case FOUND -> found(sender, p.from(), in);
            case HELLO -> {
                clientAddress.put(sender, p.from());
                clientSeen.put(sender, round);
                deliverWaiting(sender, outbox, true);
            }
            case STORE -> {
                int recipient = in.recipients()[0];
                stored.computeIfAbsent(recipient, k -> new HashSet<>()).add(in.messages()[0]);
                outbox.send(p.from(), new Payload(Payload.Type.ACK, Payload.NO_ADDRESSES, in.messages(), in.recipients()));
                pushIfSeen(recipient, round, outbox);
            }
            case RECORD_STORE -> {
                int recipient = in.recipients()[0];
                int owner = in.recipients()[1];
                int version = in.recipients()[2];
                keep(recipient, owner, new Stored(version, in.recipients()[3], in.addresses()));
                outbox.send(p.from(), new Payload(Payload.Type.RECORD_ACK, Payload.NO_ADDRESSES, Payload.NO_MESSAGES,
                        new int[] {recipient, version, owner}));
                pushIfSeen(recipient, round, outbox);
            }
            case ACK -> {
                for (Pending m : pending) {
                    if (m.id == in.messages()[0]) {
                        m.storedOn.add(sender);
                    }
                }
            }
            case RECORD_ACK -> {
                int[] r = in.recipients();
                for (Pending m : pending) {
                    if (m.isRecord() && m.to == r[0] && m.version == r[1] && r[2] == me) {
                        m.storedOn.add(sender);
                    }
                }
            }
            case DELIVER -> outbox.send(p.from(), new Payload(Payload.Type.CONSUMED, Payload.NO_ADDRESSES,
                    in.messages(), Payload.NO_MESSAGES));
            case RECORD -> {
                int owner = in.recipients()[0];
                learnRecord(owner, in.recipients()[1], in.recipients()[2], in.addresses());
                outbox.send(p.from(), new Payload(Payload.Type.CONSUMED, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, new int[] {owner}));
            }
            case CONSUMED -> {
                Set<Integer> waiting = stored.get(sender);
                if (waiting != null) {
                    for (int id : in.messages()) {
                        waiting.remove(id);
                    }
                }
                Map<Integer, Stored> waitingRecords = records.get(sender);
                if (waitingRecords != null) {
                    for (int owner : in.recipients()) {
                        waitingRecords.remove(owner);
                    }
                }
            }
            default -> { }
        }
    }

    private void found(int sender, long from, Payload in) {
        Lookup l = lookups.get(in.recipients()[1]);
        if (l == null || !l.asked.containsKey(sender)) {
            return;
        }
        l.answered.add(sender);
        l.candidates.put(sender, from);
        Entry voucher = entry(sender);
        for (long a : in.addresses()) {
            int node = Address.node(a);
            if (node == me || !Address.isOpen(a) || l.failed.contains(node)) {
                continue;
            }
            if (options.trust() == Trust.LOCAL && !inTable(node)) {
                continue; // only nodes we already trust take part
            }
            l.candidates.merge(node, a, Math::max);
            switch (options.trust()) {
                case ANYONE -> add(a, NO_FRIEND);
                case TRANSITIVE -> {
                    if (voucher != null) {
                        add(a, voucher.friend);
                    }
                }
                case SAMPLES -> { } // used for this lookup only
                case LOCAL -> { }
            }
        }
    }

    private void learnRecord(int owner, int version, int mineCount, long[] addresses) {
        if (!friends.contains(owner)) {
            return;
        }
        Mailboxes known = friendMailboxes.get(owner);
        if (known == null || known.version() < version) {
            Map<Integer, Long> nodes = new LinkedHashMap<>();
            for (int i = 0; i < mineCount; i++) {
                nodes.put(Address.node(addresses[i]), addresses[i]);
            }
            friendMailboxes.put(owner, new Mailboxes(version, nodes));
            for (Pending m : pending) {
                if (m.to == owner && !m.searching) {
                    m.nextTry = 0; // store by the new record at once
                }
            }
        }
        for (long a : addresses) {
            add(a, owner);
        }
    }

    private void keep(int recipient, int owner, Stored record) {
        if (recipient == me) {
            learnRecord(owner, record.version(), record.mineCount(), record.addresses());
            return;
        }
        Map<Integer, Stored> byOwner = records.computeIfAbsent(recipient, k -> new HashMap<>());
        Stored old = byOwner.get(owner);
        if (old == null || old.version() < record.version()) {
            byOwner.put(owner, record);
        }
    }

    // ---- Lookups -------------------------------------------------------------

    private void start(int key, Purpose purpose, int round, Outbox outbox) {
        for (Lookup l : lookups.values()) {
            if (l.key == key && l.purpose == purpose) {
                return; // already searching
            }
        }
        Lookup l = new Lookup(nextSerial++, key, purpose);
        for (long a : closest(l.point, K)) {
            l.candidates.put(Address.node(a), a);
        }
        if (open) {
            l.candidates.put(me, myAddress);
            l.answered.add(me);
            l.asked.put(me, tick);
        }
        lookups.put(l.serial, l);
        advance(l, round, outbox);
    }

    /** Asks up to ALPHA of the K closest candidates at a time; ends when all K have answered or failed. */
    private void advance(Lookup l, int round, Outbox outbox) {
        for (Map.Entry<Integer, Integer> a : l.asked.entrySet()) {
            int node = a.getKey();
            if (!l.answered.contains(node) && !l.failed.contains(node) && tick - a.getValue() >= TIMEOUT_TICKS) {
                l.failed.add(node);
                failed(node);
            }
        }
        List<Integer> shortlist = new ArrayList<>();
        for (int node : l.candidates.keySet()) {
            if (!l.failed.contains(node)) {
                shortlist.add(node);
            }
        }
        shortlist.sort(Comparator.comparing((Integer n) -> Mailbox.hash(n) ^ l.point, Long::compareUnsigned));
        shortlist = shortlist.subList(0, Math.min(K, shortlist.size()));
        int waiting = 0;
        for (int node : shortlist) {
            if (l.asked.containsKey(node) && !l.answered.contains(node)) {
                waiting++;
            }
        }
        for (int node : shortlist) {
            if (waiting >= ALPHA) {
                break;
            }
            if (!l.asked.containsKey(node)) {
                l.asked.put(node, tick);
                waiting++;
                outbox.send(l.candidates.get(node), new Payload(Payload.Type.FIND, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, new int[] {l.key, l.serial}));
            }
        }
        if (waiting > 0) {
            return;
        }
        lookups.remove(l.serial);
        Map<Integer, Long> result = new LinkedHashMap<>();
        Set<Integer> throughFriends = new HashSet<>();
        for (int node : shortlist) {
            if (!l.answered.contains(node) || result.size() >= replicas) {
                continue;
            }
            if (options.trust() == Trust.LOCAL) {
                // Each mailbox node came through a different friend, so one bad friend spoils at most one.
                Entry e = entry(node);
                int friend = e == null ? NO_FRIEND : e.friend;
                if (friend != NO_FRIEND && !throughFriends.add(friend)) {
                    continue;
                }
            }
            result.put(node, l.candidates.get(node));
        }
        finished(l, result, round, outbox);
    }

    private void finished(Lookup l, Map<Integer, Long> result, int round, Outbox outbox) {
        switch (l.purpose) {
            case SELF -> {
                if (result.isEmpty()) {
                    return; // keep the old ones
                }
                for (Map.Entry<Integer, Long> box : result.entrySet()) {
                    if (!mine.containsKey(box.getKey()) && box.getKey() != me) {
                        outbox.sendTcp(box.getValue(), Payload.of(Payload.Type.HELLO));
                        greetedAt.put(box.getKey(), tick);
                    }
                }
                mine.clear();
                mine.putAll(result);
            }
            case SEND -> {
                for (Pending m : pending) {
                    if (m.searching && m.to == l.key) {
                        m.searching = false;
                        m.targets.clear();
                        m.targets.putAll(result);
                        store(m, round, outbox);
                    }
                }
            }
            case REPUBLISH -> copyTo(l.key, result, outbox);
            case REFRESH -> { }
        }
    }

    // ---- As a recipient ------------------------------------------------------

    /** Greets our mailbox nodes; one that does not answer counts as a failure and we look again. */
    private void greet(int round, boolean cameOnline, Outbox outbox) {
        for (Map.Entry<Integer, Integer> g : new ArrayList<>(greetedAt.entrySet())) {
            int node = g.getKey();
            if (tick - g.getValue() >= TIMEOUT_TICKS && heardAt.getOrDefault(node, Integer.MIN_VALUE) < g.getValue()) {
                greetedAt.remove(node);
                failed(node);
                mine.remove(node);
                if (round - lastSelfLookup >= 1) {
                    lastSelfLookup = round;
                    start(me, Purpose.SELF, round, outbox);
                }
            }
        }
        if (!cameOnline && round - lastGreet < GREET_ROUNDS) {
            return;
        }
        lastGreet = round;
        for (Map.Entry<Integer, Long> box : mine.entrySet()) {
            if (box.getKey() != me) {
                outbox.sendTcp(box.getValue(), Payload.of(Payload.Type.HELLO));
                greetedAt.put(box.getKey(), tick);
            }
        }
    }

    /**
     * Leaves a new record with every friend when fewer than 2 of the mailbox
     * nodes we told them about are still ours: while one is left, a sender
     * still reaches us. In SAMPLES mode also every hour, to send the sample.
     */
    private void announce(int round) {
        long kept = announced.stream().filter(mine::containsKey).count();
        boolean drifted = !mine.isEmpty() && kept < Math.min(2, mine.size());
        boolean periodic = samples() && round - lastRecord >= RECORD_ROUNDS;
        if (!periodic && !(drifted && round - lastRecord >= RECORD_MIN_ROUNDS)) {
            return;
        }
        announced.clear();
        announced.addAll(mine.keySet());
        lastRecord = round;
        myVersion++;
        long[] boxes = mine.values().stream().mapToLong(Long::longValue).toArray();
        pending.removeIf(Pending::isRecord);
        for (int friend : friends) {
            long[] sample = samples() ? sample() : Payload.NO_ADDRESSES;
            long[] addresses = Arrays.copyOf(boxes, boxes.length + sample.length);
            System.arraycopy(sample, 0, addresses, boxes.length, sample.length);
            pending.add(new Pending(-1, friend, myVersion, addresses, boxes.length));
        }
    }

    // ---- As a sender ---------------------------------------------------------

    private void sendPending(int round, Outbox outbox) {
        // A message waits for every mailbox node; a record is replaced soon anyway, and one copy is enough.
        pending.removeIf(m -> !m.targets.isEmpty()
                && (m.isRecord() ? !m.storedOn.isEmpty() : m.storedOn.containsAll(m.targets.keySet())));
        for (Pending m : pending) {
            if (m.searching || round < m.nextTry) {
                continue;
            }
            m.attempts++;
            Mailboxes cached = options.records() ? friendMailboxes.get(m.to) : null;
            if (cached != null && !cached.nodes().isEmpty() && cached.version() != m.usedVersion) {
                // The friend told us where its mailbox is. If that is out of date, look it up in 5 s.
                m.usedVersion = cached.version();
                m.nextTry = round + 1;
                m.targets.clear();
                m.targets.putAll(cached.nodes());
                store(m, round, outbox);
                continue;
            }
            m.nextTry = round + Math.min(FIRST_RETRY_ROUNDS << Math.min(m.attempts - 1, 20), LONGEST_RETRY_ROUNDS);
            m.searching = true;
            start(m.to, Purpose.SEND, round, outbox);
        }
    }

    private void store(Pending m, int round, Outbox outbox) {
        for (Map.Entry<Integer, Long> box : m.targets.entrySet()) {
            if (m.storedOn.contains(box.getKey())) {
                continue;
            }
            if (box.getKey() == me) {
                if (m.isRecord()) {
                    keep(m.to, me, new Stored(m.version, m.mineCount, m.addresses));
                } else {
                    stored.computeIfAbsent(m.to, k -> new HashSet<>()).add(m.id);
                }
                m.storedOn.add(me);
                pushIfSeen(m.to, round, outbox);
                continue;
            }
            outbox.send(box.getValue(), storePacket(m));
        }
    }

    private Payload storePacket(Pending m) {
        if (m.isRecord()) {
            return new Payload(Payload.Type.RECORD_STORE, m.addresses, Payload.NO_MESSAGES,
                    new int[] {m.to, me, m.version, m.mineCount});
        }
        return new Payload(Payload.Type.STORE, Payload.NO_ADDRESSES, new int[] {m.id}, new int[] {m.to});
    }

    // ---- As a mailbox --------------------------------------------------------

    /** Sends a client what is waiting. An answer to a greeting is sent even if empty: it shows we are alive. */
    private void deliverWaiting(int client, Outbox outbox, boolean greeting) {
        long address = clientAddress.get(client);
        int[] ids = stored.getOrDefault(client, Set.of()).stream().mapToInt(Integer::intValue).toArray();
        if (greeting || ids.length > 0) {
            outbox.send(address, new Payload(Payload.Type.DELIVER, Payload.NO_ADDRESSES, ids, Payload.NO_MESSAGES));
        }
        for (Map.Entry<Integer, Stored> r : records.getOrDefault(client, Map.of()).entrySet()) {
            Stored s = r.getValue();
            outbox.send(address, new Payload(Payload.Type.RECORD, s.addresses(), Payload.NO_MESSAGES,
                    new int[] {r.getKey(), s.version(), s.mineCount()}));
        }
    }

    private boolean hasWaiting(int client) {
        return !stored.getOrDefault(client, Set.of()).isEmpty() || !records.getOrDefault(client, Map.of()).isEmpty();
    }

    private void pushIfSeen(int client, int round, Outbox outbox) {
        Integer seen = clientSeen.get(client);
        if (seen != null && round - seen <= 2 * GREET_ROUNDS) {
            deliverWaiting(client, outbox, false);
        }
    }

    /** A client may be asleep when we push; its TCP connection delivers when it wakes. */
    private void pushAgain(int round, Outbox outbox) {
        if (round % PUSH_RETRY_ROUNDS != 0 || round == lastPush) {
            return;
        }
        lastPush = round;
        for (int client : stored.keySet()) {
            if (!stored.get(client).isEmpty()) {
                pushIfSeen(client, round, outbox);
            }
        }
    }

    private Set<Integer> waitingClients() {
        Set<Integer> clients = new HashSet<>();
        for (int client : stored.keySet()) {
            if (hasWaiting(client)) {
                clients.add(client);
            }
        }
        for (int client : records.keySet()) {
            if (hasWaiting(client)) {
                clients.add(client);
            }
        }
        return clients;
    }

    private void republish(int round, Outbox outbox) {
        if (round - lastRepublish < republishRounds) {
            return;
        }
        lastRepublish = round;
        for (int client : waitingClients()) {
            start(client, Purpose.REPUBLISH, round, outbox);
        }
    }

    /** We are no longer open, so nobody can reach us: copy everything to where it will be looked for. */
    private void handOff(int round, Outbox outbox) {
        for (int client : waitingClients()) {
            start(client, Purpose.REPUBLISH, round, outbox);
        }
    }

    private void copyTo(int client, Map<Integer, Long> boxes, Outbox outbox) {
        Set<Integer> ids = stored.getOrDefault(client, Set.of());
        Map<Integer, Stored> waitingRecords = records.getOrDefault(client, Map.of());
        for (Map.Entry<Integer, Long> box : boxes.entrySet()) {
            if (box.getKey() == me) {
                continue;
            }
            for (int id : ids) {
                if (!copied.add(((long) id << 32) | box.getKey())) {
                    continue;
                }
                outbox.send(box.getValue(), new Payload(Payload.Type.STORE, Payload.NO_ADDRESSES,
                        new int[] {id}, new int[] {client}));
            }
            for (Map.Entry<Integer, Stored> r : waitingRecords.entrySet()) {
                Stored s = r.getValue();
                long key = ((long) -(r.getKey() * 1_000_003 + s.version()) << 32) | box.getKey();
                if (!copied.add(key)) {
                    continue;
                }
                outbox.send(box.getValue(), new Payload(Payload.Type.RECORD_STORE, s.addresses(), Payload.NO_MESSAGES,
                        new int[] {client, r.getKey(), s.version(), s.mineCount()}));
            }
        }
    }

    @Override
    String describe() {
        int size = 0;
        for (LinkedHashMap<Integer, Entry> b : buckets) {
            size += b.size();
        }
        return "table=" + size + " mine=" + mine.keySet() + " pending=" + pending.size() + " lookups=" + lookups.size()
                + " stored=" + stored.values().stream().mapToInt(Set::size).sum()
                + " friendMailboxes=" + friendMailboxes.size() + " recordVersion=" + myVersion;
    }
}

/**
 * The adversary against Kademlia. It runs open, always-on nodes that know the
 * address of every honest open node (by scanning). Every hour it sends each
 * of them a request, so that it gets into their tables where strangers are
 * taken. It answers lookups with its own nodes closest to the key, accepts
 * messages and records and drops them. A node that has honest friends (see
 * --attack-edges) hands them all its colleagues when they meet.
 */
final class KademliaAdversary extends Peer {
    private final Scenario scenario;
    private final List<Integer> colleagues = new ArrayList<>();
    private final Random random;
    private int lastScan = Integer.MIN_VALUE / 2;
    private int round;

    KademliaAdversary(int me, Scenario scenario) {
        super(me);
        this.scenario = scenario;
        this.random = new Random(me * 31L + 3);
        for (int v = 0; v < scenario.params.nodes; v++) {
            if (scenario.adversary[v]) {
                colleagues.add(v);
            }
        }
    }

    @Override
    void friendAdded(int friend, long address) { }

    @Override
    void messageWritten(int id, int to) { }

    @Override
    Introduction introduction() {
        long[] all = colleagues.stream().mapToLong(n -> Address.of(n, scenario.session[round][n])).toArray();
        return new Introduction(all, all);
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        this.round = round;
        for (Packet p : inbox) {
            Payload in = p.payload();
            switch (in.type()) {
                case FIND -> outbox.send(p.from(), new Payload(Payload.Type.FOUND, ours(round, in.recipients()[0]),
                        Payload.NO_MESSAGES, in.recipients()));
                case STORE -> outbox.send(p.from(), new Payload(Payload.Type.ACK, Payload.NO_ADDRESSES,
                        in.messages(), in.recipients()));
                case RECORD_STORE -> outbox.send(p.from(), new Payload(Payload.Type.RECORD_ACK, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, new int[] {in.recipients()[0], in.recipients()[2], in.recipients()[1]}));
                case HELLO -> outbox.send(p.from(), new Payload(Payload.Type.DELIVER, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, Payload.NO_MESSAGES));
                default -> { }
            }
        }
        if (round - lastScan < Kademlia.REFRESH_ROUNDS) {
            return;
        }
        lastScan = round;
        for (int v = 0; v < scenario.params.nodes; v++) {
            if (!scenario.adversary[v] && scenario.online[round][v] && scenario.nat[round][v] == Nat.OPEN) {
                outbox.send(Address.of(v, scenario.session[round][v]), new Payload(Payload.Type.FIND,
                        Payload.NO_ADDRESSES, Payload.NO_MESSAGES, new int[] {random.nextInt(), -1}));
            }
        }
    }

    private long[] ours(int round, int key) {
        long point = Mailbox.hash(key);
        return colleagues.stream()
                .sorted(Comparator.comparing((Integer n) -> Mailbox.hash(n) ^ point, Long::compareUnsigned))
                .limit(Kademlia.K)
                .mapToLong(n -> Address.of(n, scenario.session[round][n]))
                .toArray();
    }
}
