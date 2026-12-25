package mesh.model;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * Mailboxes on trusted open nodes that repair themselves.
 *
 * Trusted open nodes are open friends, the mailbox nodes of friends, and the
 * open nodes those mailbox nodes trust. Nothing is built into the app. Each node picks REPLICAS of them as its mailbox
 * and tells its friends: first in person, later with a record "my mailbox
 * nodes are these, version n" that it leaves in each friend's mailbox.
 *
 * A node greets its mailbox nodes when it comes online or changes network,
 * and then every POLL_ROUNDS. A mailbox node always answers. If it does not
 * answer while we stay online, we replace it with another trusted node and
 * send our friends a new record. The old one is not forgotten: we probe it
 * again after 1 minute, 10 minutes, 1 hour, then once a day, and on every
 * coming online, in case it comes back.
 *
 * A sender keeps a message until every current mailbox node of the
 * recipient has confirmed it, retrying with a growing interval. It never
 * gives up.
 */
final class Healing extends Peer {
    static final int REPLICAS = 3;
    static final int POLL_ROUNDS = 120;
    static final int ANSWER_ROUNDS = 4;
    static final int FIRST_RETRY_ROUNDS = 3;
    static final int LONGEST_RETRY_ROUNDS = 720;
    static final int PUSH_RETRY_ROUNDS = 3;
    static final int[] PROBE_ROUNDS = {12, 120, 720, 17280};

    private record Mailboxes(int version, List<Integer> nodes) {}

    /** Something we must leave in a friend's mailbox: a message or our new record. */
    private static final class Pending {
        final int message; // message id, or -1 for our record
        final int friend;
        final Set<Integer> storedOn = new HashSet<>();
        int targetsVersion = -1;
        int attempts;
        int nextTry;

        Pending(int message, int friend) {
            this.message = message;
            this.friend = friend;
        }
    }

    private static final class Suspect {
        int step;
        int nextProbe;
        int lastProbe = -1;
    }

    // As a client.
    private final Set<Integer> trusted = new TreeSet<>();
    private final Set<Integer> friends = new HashSet<>();
    private final Map<Integer, Mailboxes> friendMailboxes = new HashMap<>();
    private final List<Pending> pending = new ArrayList<>();
    private final Map<Integer, Suspect> suspects = new HashMap<>();
    private final Map<Integer, Integer> lastGreeted = new HashMap<>();
    private final Map<Integer, Integer> lastHeard = new HashMap<>();
    private List<Integer> mine;
    private int myVersion;
    private int lastPoll = Integer.MIN_VALUE / 2;
    private int onlineSince;
    private int lastPushRound = -1;

    // As a mailbox, on open nodes.
    private final boolean blackhole;
    private final Map<Integer, Set<Integer>> stored = new HashMap<>(); // recipient -> message ids
    private final Map<Integer, Map<Integer, Mailboxes>> records = new HashMap<>(); // recipient -> owner -> record
    private final Map<Integer, Long> clientAddress = new HashMap<>();
    private final Map<Integer, Integer> clientSeen = new HashMap<>();

    Healing(int me, boolean blackhole) {
        super(me);
        this.blackhole = blackhole;
    }

    @Override
    void friendAdded(int friend, long address) {
        friends.add(friend);
        if (learnOpen(address)) {
            trusted.add(friend);
        }
    }

    /** We tell a new friend where our mailbox is, and every open node we trust. */
    @Override
    Introduction introduction() {
        return new Introduction(toAddresses(mine()), toAddresses(new ArrayList<>(trusted)));
    }

    @Override
    void introduced(int friend, Introduction introduction) {
        List<Integer> nodes = toNodes(introduction.mailboxes());
        friendMailboxes.put(friend, new Mailboxes(0, nodes));
        trusted.addAll(nodes);
        trusted.addAll(toNodes(introduction.known()));
    }

    @Override
    void messageWritten(int id, int to) {
        pending.add(new Pending(id, to));
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        if (context.justOnline()) {
            onlineSince = round;
        }
        if (context.nat() == Nat.OPEN) {
            heardFromAddress(context.address());
            trusted.add(me);
        }
        for (Packet p : inbox) {
            handle(round, p, outbox);
        }
        if (context.nat() == Nat.OPEN) {
            pushAgain(round, outbox);
        }
        replaceSilentMailboxes(round);
        fillMailboxes();
        greet(round, context, outbox);
        probeSuspects(round, context, outbox);
        sendPending(round, outbox);
    }

    // ---- As a mailbox --------------------------------------------------------

    private void handle(int round, Packet p, Outbox outbox) {
        heardFromAddress(p.from());
        int sender = Address.node(p.from());
        Payload in = p.payload();
        switch (in.type()) {
            case HELLO -> {
                clientAddress.put(sender, p.from());
                clientSeen.put(sender, round);
                deliverWaiting(sender, outbox);
            }
            case STORE -> {
                int id = in.messages()[0];
                int recipient = in.recipients()[0];
                if (!blackhole) {
                    stored.computeIfAbsent(recipient, k -> new HashSet<>()).add(id);
                }
                outbox.send(p.from(), new Payload(Payload.Type.ACK, Payload.NO_ADDRESSES, new int[] {id},
                        new int[] {recipient}));
                pushIfOnline(recipient, round, outbox);
            }
            case RECORD_STORE -> {
                int recipient = in.recipients()[0];
                int owner = in.recipients()[1];
                int version = in.recipients()[2];
                if (recipient == me) {
                    // We are our own mailbox: the record is for us.
                    learnRecord(owner, version, in.addresses());
                } else if (!blackhole) {
                    keepNewest(records.computeIfAbsent(recipient, k -> new HashMap<>()), owner,
                            new Mailboxes(version, toNodes(in.addresses())));
                }
                outbox.send(p.from(), new Payload(Payload.Type.RECORD_ACK, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, new int[] {recipient, version}));
                pushIfOnline(recipient, round, outbox);
            }
            case CONSUMED -> {
                Set<Integer> waiting = stored.get(sender);
                if (waiting != null) {
                    for (int id : in.messages()) {
                        waiting.remove(id);
                    }
                }
                Map<Integer, Mailboxes> waitingRecords = records.get(sender);
                if (waitingRecords != null) {
                    for (int owner : in.recipients()) {
                        waitingRecords.remove(owner);
                    }
                }
            }

            // ---- As a client -----------------------------------------------------

            case ACK -> {
                for (Pending m : pending) {
                    if (m.message == in.messages()[0] && m.friend == in.recipients()[0]) {
                        m.storedOn.add(sender);
                    }
                }
            }
            case RECORD_ACK -> {
                for (Pending m : pending) {
                    if (m.message < 0 && m.friend == in.recipients()[0]) {
                        m.storedOn.add(sender);
                    }
                }
            }
            case DELIVER -> {
                heardFrom(sender, round);
                trusted.addAll(toNodes(in.addresses()));
                outbox.send(p.from(), new Payload(Payload.Type.CONSUMED, Payload.NO_ADDRESSES,
                        in.messages(), Payload.NO_MESSAGES));
            }
            case RECORD -> {
                heardFrom(sender, round);
                int owner = in.recipients()[0];
                learnRecord(owner, in.recipients()[1], in.addresses());
                outbox.send(p.from(), new Payload(Payload.Type.CONSUMED, Payload.NO_ADDRESSES,
                        Payload.NO_MESSAGES, new int[] {owner}));
            }
            default -> { }
        }
    }

    private void learnRecord(int owner, int version, long[] addresses) {
        Mailboxes known = friendMailboxes.get(owner);
        if (known == null || known.version() < version) {
            List<Integer> nodes = toNodes(addresses);
            friendMailboxes.put(owner, new Mailboxes(version, nodes));
            trusted.addAll(nodes);
        }
    }

    /** Answers a greeting: everything waiting, or an empty reply that shows we are alive. */
    private void deliverWaiting(int client, Outbox outbox) {
        long address = clientAddress.get(client);
        int[] ids = stored.getOrDefault(client, Set.of()).stream().mapToInt(Integer::intValue).toArray();
        // The reply also carries the open nodes we trust: that is how a client
        // searches the graph beyond its friends.
        outbox.send(address, new Payload(Payload.Type.DELIVER, toAddresses(new ArrayList<>(trusted)), ids,
                Payload.NO_MESSAGES));
        for (Map.Entry<Integer, Mailboxes> record : records.getOrDefault(client, Map.of()).entrySet()) {
            Mailboxes r = record.getValue();
            outbox.send(address, new Payload(Payload.Type.RECORD, toAddresses(r.nodes()), Payload.NO_MESSAGES,
                    new int[] {record.getKey(), r.version()}));
        }
    }

    private void pushIfOnline(int client, int round, Outbox outbox) {
        Integer seen = clientSeen.get(client);
        if (seen != null && round - seen <= 2 * POLL_ROUNDS) {
            deliverWaiting(client, outbox);
        }
    }

    /**
     * A client may be asleep when we push to it. Keep pushing while it was
     * seen recently: its TCP connection delivers the moment it wakes up.
     */
    private void pushAgain(int round, Outbox outbox) {
        if (round % PUSH_RETRY_ROUNDS != 0 || round == lastPushRound) {
            return;
        }
        lastPushRound = round;
        Set<Integer> clients = new HashSet<>();
        stored.forEach((client, ids) -> {
            if (!ids.isEmpty()) {
                clients.add(client);
            }
        });
        records.forEach((client, waiting) -> {
            if (!waiting.isEmpty()) {
                clients.add(client);
            }
        });
        for (int client : clients) {
            pushIfOnline(client, round, outbox);
        }
    }

    // ---- As a client ---------------------------------------------------------

    private List<Integer> mine() {
        if (mine == null) {
            mine = new ArrayList<>(closest(REPLICAS, Set.of()));
        }
        return mine;
    }

    private void heardFrom(int node, int round) {
        lastHeard.put(node, round);
        if (suspects.remove(node) != null && mine().size() < REPLICAS && !mine().contains(node)) {
            mine().add(node);
            announce();
        }
    }

    /** A mailbox node that did not answer our greeting while we stayed online is replaced. */
    private void replaceSilentMailboxes(int round) {
        for (int node : new ArrayList<>(mine())) {
            Integer greeted = lastGreeted.get(node);
            if (node == me || greeted == null || greeted < onlineSince || round - greeted < ANSWER_ROUNDS) {
                continue;
            }
            if (lastHeard.getOrDefault(node, Integer.MIN_VALUE) >= greeted) {
                continue;
            }
            mine.remove(Integer.valueOf(node));
            Suspect suspect = new Suspect();
            suspect.nextProbe = round + PROBE_ROUNDS[0];
            suspects.put(node, suspect);
            Set<Integer> excluded = new HashSet<>(mine);
            excluded.addAll(suspects.keySet());
            List<Integer> replacement = closest(1, excluded);
            mine.addAll(replacement);
            announce();
        }
    }

    /** With fewer than REPLICAS mailbox nodes, take newly found trusted open nodes. */
    private void fillMailboxes() {
        if (mine().size() >= REPLICAS) {
            return;
        }
        Set<Integer> excluded = new HashSet<>(mine);
        excluded.addAll(suspects.keySet());
        List<Integer> more = closest(REPLICAS - mine.size(), excluded);
        if (!more.isEmpty()) {
            mine.addAll(more);
            announce();
        }
    }

    /** Leaves our new mailbox record with every friend. */
    private void announce() {
        myVersion++;
        pending.removeIf(m -> m.message < 0);
        for (int friend : friends) {
            pending.add(new Pending(-1, friend));
        }
    }

    private void greet(int round, Context context, Outbox outbox) {
        boolean due = context.justOnline() || context.newSession() || round - lastPoll >= POLL_ROUNDS;
        if (!due) {
            return;
        }
        lastPoll = round;
        for (int node : mine()) {
            if (node != me) {
                outbox.sendTcp(openAddressOf(node), Payload.of(Payload.Type.HELLO));
                lastGreeted.put(node, round);
            }
        }
    }

    private void probeSuspects(int round, Context context, Outbox outbox) {
        boolean cameOnline = context.justOnline() || context.newSession();
        for (Map.Entry<Integer, Suspect> entry : suspects.entrySet()) {
            Suspect s = entry.getValue();
            if (!cameOnline && round < s.nextProbe) {
                continue;
            }
            outbox.send(openAddressOf(entry.getKey()), Payload.of(Payload.Type.HELLO));
            if (round >= s.nextProbe) {
                s.step = Math.min(s.step + 1, PROBE_ROUNDS.length - 1);
                s.nextProbe = round + PROBE_ROUNDS[s.step];
            }
        }
    }

    private void sendPending(int round, Outbox outbox) {
        pending.removeIf(m -> {
            Mailboxes target = friendMailboxes.get(m.friend);
            return target != null && !target.nodes().isEmpty() && m.storedOn.containsAll(target.nodes());
        });
        for (Pending m : pending) {
            Mailboxes target = friendMailboxes.get(m.friend);
            if (target == null || target.nodes().isEmpty()) {
                continue;
            }
            if (m.targetsVersion != target.version()) {
                m.targetsVersion = target.version();
                m.attempts = 0;
                m.nextTry = round;
            }
            if (round < m.nextTry) {
                continue;
            }
            m.attempts++;
            m.nextTry = round + Math.min(FIRST_RETRY_ROUNDS << Math.min(m.attempts - 1, 20), LONGEST_RETRY_ROUNDS);
            for (int node : target.nodes()) {
                if (m.storedOn.contains(node)) {
                    continue;
                }
                if (node == me) {
                    storeLocally(m);
                    pushIfOnline(m.friend, round, outbox);
                    continue;
                }
                outbox.send(openAddressOf(node), storePacket(m));
            }
        }
    }

    private Payload storePacket(Pending m) {
        if (m.message >= 0) {
            return new Payload(Payload.Type.STORE, Payload.NO_ADDRESSES, new int[] {m.message}, new int[] {m.friend});
        }
        return new Payload(Payload.Type.RECORD_STORE, toAddresses(mine()), Payload.NO_MESSAGES,
                new int[] {m.friend, me, myVersion});
    }

    private void storeLocally(Pending m) {
        if (m.message >= 0) {
            stored.computeIfAbsent(m.friend, k -> new HashSet<>()).add(m.message);
        } else {
            keepNewest(records.computeIfAbsent(m.friend, k -> new HashMap<>()), me,
                    new Mailboxes(myVersion, List.copyOf(mine())));
        }
        m.storedOn.add(me);
    }

    private static void keepNewest(Map<Integer, Mailboxes> byOwner, int owner, Mailboxes record) {
        Mailboxes old = byOwner.get(owner);
        if (old == null || old.version() < record.version()) {
            byOwner.put(owner, record);
        }
    }

    /** The trusted open nodes closest to hash(me), leaving out some. */
    private List<Integer> closest(int count, Set<Integer> excluded) {
        long point = Mailbox.hash(me);
        List<Integer> nodes = new ArrayList<>();
        for (int n : trusted) {
            if (!excluded.contains(n)) {
                nodes.add(n);
            }
        }
        nodes.sort(Comparator.comparing((Integer n) -> Mailbox.hash(n) - point, Long::compareUnsigned));
        return nodes.subList(0, Math.min(count, nodes.size()));
    }

    @Override
    String describe() {
        StringBuilder friendsBoxes = new StringBuilder();
        friendMailboxes.forEach((f, r) -> friendsBoxes.append(" n").append(f).append("=v").append(r.version()).append(r.nodes()));
        return "mine=v" + myVersion + mine + " suspects=" + suspects.keySet() + " trusted=" + trusted
                + " pending=" + pending.size() + " friends:" + friendsBoxes;
    }

    private long[] toAddresses(List<Integer> nodes) {
        return openAddresses(nodes);
    }

    private List<Integer> toNodes(long[] addresses) {
        List<Integer> nodes = new ArrayList<>();
        for (long a : addresses) {
            learnOpen(a);
            nodes.add(Address.node(a));
        }
        return nodes;
    }
}
