package mesh.model;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;

/**
 * Baseline: mailboxes on open nodes.
 *
 * The mailbox of a node X is the `replicas` open nodes whose hashes are closest
 * to hash(X) on a ring. Every node keeps its own list of open nodes, learned
 * from friends and from replies, and open nodes gossip their full lists to
 * each other. This is a one-hop DHT, not Kademlia: lookups cost nothing, but
 * every node must know the open nodes well enough to agree on the closest ones.
 *
 * A closed node tells its mailbox nodes where it is with a TCP packet when it
 * comes online or changes network, and then every POLL_ROUNDS to keep the TCP
 * connection alive. The mailbox node answers over that connection with whatever
 * is waiting, and pushes new messages as they arrive. A sender hands a message
 * to the recipient's mailbox nodes and retries until all of them confirm.
 */
final class Mailbox extends Peer {
    static final int POLL_ROUNDS = 120;
    static final int RETRY_ROUNDS = 3;
    static final int GIVE_UP_ROUNDS = 360;
    static final int GOSSIP_ROUNDS = 30;
    static final int SAMPLE = 50;

    private static final class Pending {
        final int id;
        final int to;
        int firstTry = -1;
        int lastTry = -1;
        final Set<Integer> storedOn = new HashSet<>();

        Pending(int id, int to) {
            this.id = id;
            this.to = to;
        }
    }

    private final Random random;
    private final Set<Integer> openNodes = new TreeSet<>();
    private final List<Pending> pending = new ArrayList<>();
    private int lastPoll = Integer.MIN_VALUE / 2;
    private int lastGossip = 0;
    private int lastPushRound = -1;
    private final int replicas;
    private final boolean retryPush;
    private final boolean blackhole;
    private final boolean friendTrust;
    private final Set<Integer> trusted = new TreeSet<>(); // friend-trust mode: open nodes we may use
    private List<Integer> mine; // friend-trust mode: our mailbox nodes, fixed at first use
    private final Map<Integer, List<Integer>> friendMailboxes = new HashMap<>();

    // Used only on open nodes, as a mailbox.
    private final Map<Integer, Set<Integer>> stored = new HashMap<>(); // recipient -> message ids
    private final Map<Integer, Long> recipientAddress = new HashMap<>();
    private final Map<Integer, Integer> recipientSeen = new HashMap<>();

    /**
     * replicas: how many open nodes hold a mailbox. retryPush: see pushAgain.
     * blackhole: an adversary that behaves like an honest mailbox but keeps nothing.
     */
    record Options(int replicas, boolean retryPush, boolean blackhole, boolean friendTrust) {}

    Mailbox(int me, Options options) {
        super(me);
        this.random = new Random(me);
        this.replicas = options.replicas();
        this.retryPush = options.retryPush();
        this.blackhole = options.blackhole();
        this.friendTrust = options.friendTrust();
    }

    @Override
    void friendAdded(int friend, long address) {
        if (friendTrust) {
            if (learnOpen(address)) {
                trusted.add(friend);
            }
        } else {
            learn(address);
        }
    }

    /** Friend-trust mode: the open nodes that hold our mailbox, told to a new friend. */
    @Override
    Introduction introduction() {
        if (!friendTrust) {
            // A DHT is joined through friends: tell them every open node we know.
            return new Introduction(Payload.NO_ADDRESSES, openAddresses(openNodes));
        }
        return new Introduction(openAddresses(mailboxOf(me)), Payload.NO_ADDRESSES);
    }

    @Override
    void introduced(int friend, Introduction introduction) {
        if (!friendTrust) {
            for (long a : introduction.known()) {
                learn(a);
            }
        }
        if (friendTrust) {
            for (long a : introduction.mailboxes()) {
                learnOpen(a);
            }
            friendMailboxes.put(friend, Arrays.stream(introduction.mailboxes()).mapToObj(Address::node).toList());
        }
    }

    /**
     * Where a node's mailbox is. By hash, the open nodes closest to hash(node).
     * In friend-trust mode a node picks its own mailbox nodes once, among the
     * open nodes it trusts, and tells its friends; nobody else needs to agree.
     */
    private List<Integer> mailboxOf(int node) {
        if (!friendTrust) {
            return closest(hash(node), replicas, openNodes);
        }
        if (node == me) {
            if (mine == null) {
                mine = closest(hash(me), replicas, trusted);
            }
            return mine;
        }
        return friendMailboxes.getOrDefault(node, List.of());
    }

    @Override
    void messageWritten(int id, int to) {
        pending.add(new Pending(id, to));
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        if (context.nat() == Nat.OPEN) {
            heardFromAddress(context.address());
            openNodes.add(me);
        }
        for (Packet p : inbox) {
            handle(round, p, outbox);
        }
        if (context.nat() == Nat.OPEN && !friendTrust) {
            gossip(round, outbox);
        }
        if (retryPush && context.nat() == Nat.OPEN) {
            pushAgain(round, outbox);
        }
        poll(round, context, outbox);
        sendPending(round, outbox);
    }

    private void handle(int round, Packet p, Outbox outbox) {
        heardFromAddress(p.from());
        learn(p.from());
        for (long a : p.payload().addresses()) {
            learn(a);
        }
        int sender = Address.node(p.from());
        switch (p.payload().type()) {
            case HELLO -> {
                recipientAddress.put(sender, p.from());
                recipientSeen.put(sender, round);
                deliverWaiting(sender, outbox);
            }
            case STORE -> {
                int[] ids = p.payload().messages();
                int[] to = p.payload().recipients();
                for (int i = 0; i < ids.length; i++) {
                    if (!blackhole) {
                        stored.computeIfAbsent(to[i], k -> new HashSet<>()).add(ids[i]);
                    }
                }
                outbox.send(p.from(), new Payload(Payload.Type.ACK, Payload.NO_ADDRESSES, ids, Payload.NO_MESSAGES));
                for (int recipient : Arrays.stream(to).distinct().toArray()) {
                    Integer seen = recipientSeen.get(recipient);
                    if (seen != null && round - seen <= 2 * POLL_ROUNDS) {
                        deliverWaiting(recipient, outbox);
                    }
                }
            }
            case ACK -> {
                for (int id : p.payload().messages()) {
                    for (Pending m : pending) {
                        if (m.id == id) {
                            m.storedOn.add(sender);
                        }
                    }
                }
            }
            case DELIVER -> {
                Payload consumed = new Payload(Payload.Type.CONSUMED, Payload.NO_ADDRESSES,
                        p.payload().messages(), Payload.NO_MESSAGES);
                outbox.send(p.from(), consumed);
            }
            case CONSUMED -> {
                Set<Integer> waiting = stored.get(sender);
                if (waiting != null) {
                    for (int id : p.payload().messages()) {
                        waiting.remove(id);
                    }
                }
            }
            default -> { }
        }
    }

    /** Sends a recipient everything waiting for it, and a sample of the open nodes we know. */
    private void deliverWaiting(int recipient, Outbox outbox) {
        Set<Integer> waiting = stored.getOrDefault(recipient, Set.of());
        int[] ids = waiting.stream().mapToInt(Integer::intValue).toArray();
        long[] sample = friendTrust ? Payload.NO_ADDRESSES : sample();
        outbox.send(recipientAddress.get(recipient),
                new Payload(Payload.Type.DELIVER, sample, ids, Payload.NO_MESSAGES));
    }

    /**
     * A recipient may be asleep when a message is pushed to it. Keep pushing to
     * its last address while it was seen recently: an open TCP connection
     * delivers the packet the moment the phone wakes up.
     */
    private void pushAgain(int round, Outbox outbox) {
        if (round % RETRY_ROUNDS != 0 || round == lastPushRound) {
            return;
        }
        lastPushRound = round;
        for (Map.Entry<Integer, Set<Integer>> waiting : stored.entrySet()) {
            Integer seen = recipientSeen.get(waiting.getKey());
            if (!waiting.getValue().isEmpty() && seen != null && round - seen <= 2 * POLL_ROUNDS) {
                deliverWaiting(waiting.getKey(), outbox);
            }
        }
    }

    private void gossip(int round, Outbox outbox) {
        if (round - lastGossip < GOSSIP_ROUNDS) {
            return;
        }
        lastGossip = round;
        List<Integer> others = new ArrayList<>(openNodes);
        others.remove(Integer.valueOf(me));
        if (others.isEmpty()) {
            return;
        }
        int target = others.get(random.nextInt(others.size()));
        long[] all = openAddresses(openNodes);
        outbox.send(openAddressOf(target), new Payload(Payload.Type.GOSSIP, all, Payload.NO_MESSAGES, Payload.NO_MESSAGES));
    }

    /** Tells our mailbox nodes where we are, and asks for what is waiting. */
    private void poll(int round, Context context, Outbox outbox) {
        boolean due = context.newSession() || context.justOnline() || round - lastPoll >= POLL_ROUNDS;
        if (!due) {
            return;
        }
        lastPoll = round;
        for (int node : mailboxOf(me)) {
            if (node != me) {
                outbox.sendTcp(openAddressOf(node), Payload.of(Payload.Type.HELLO));
            }
        }
    }

    private void sendPending(int round, Outbox outbox) {
        pending.removeIf(m -> m.firstTry >= 0 && round - m.firstTry > GIVE_UP_ROUNDS);
        for (Pending m : pending) {
            List<Integer> targets = mailboxOf(m.to);
            if (targets.isEmpty()) {
                continue;
            }
            if (m.storedOn.containsAll(targets)) {
                continue;
            }
            if (m.firstTry < 0) {
                m.firstTry = round;
            }
            if (m.lastTry >= 0 && round - m.lastTry < RETRY_ROUNDS) {
                continue;
            }
            m.lastTry = round;
            for (int node : targets) {
                if (node == me) {
                    stored.computeIfAbsent(m.to, k -> new HashSet<>()).add(m.id);
                    m.storedOn.add(me);
                } else if (!m.storedOn.contains(node)) {
                    Payload store = new Payload(Payload.Type.STORE, Payload.NO_ADDRESSES,
                            new int[] {m.id}, new int[] {m.to});
                    outbox.send(openAddressOf(node), store);
                }
            }
        }
    }

    private void learn(long address) {
        if (learnOpen(address)) {
            openNodes.add(Address.node(address));
        }
    }

    private long[] sample() {
        List<Integer> all = new ArrayList<>(openNodes);
        java.util.Collections.shuffle(all, random);
        return openAddresses(all.stream().limit(SAMPLE).toList());
    }

    /** The open nodes whose hashes are closest to a point on the ring. */
    private List<Integer> closest(long point, int count, Set<Integer> pool) {
        List<Integer> nodes = new ArrayList<>(pool);
        nodes.sort(Comparator.comparing((Integer n) -> ringDistance(hash(n), point), Long::compareUnsigned));
        return nodes.subList(0, Math.min(count, nodes.size()));
    }

    private static long ringDistance(long a, long b) {
        long d = a - b;
        return Long.compareUnsigned(d, -d) < 0 ? d : -d;
    }

    static long hash(int node) {
        long z = node * 0x9E3779B97F4A7C15L + 0x7F4A7C15L;
        z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
        z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
        return z ^ (z >>> 31);
    }
}
