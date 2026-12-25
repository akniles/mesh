package mesh.model;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * An address is a node number and a session number. The session number has
 * Scenario.OPEN_BIT set when the network behind it is open.
 */
final class Address {
    static long of(int node, int session) {
        return ((long) node << 20) | session;
    }

    static int node(long address) {
        return (int) (address >> 20);
    }

    static boolean isOpen(long address) {
        return (address & Scenario.OPEN_BIT) != 0;
    }
}

/** What a packet carries: other nodes' addresses and message ids. */
record Payload(Type type, long[] addresses, int[] messages, int[] recipients) {
    /** What the packet is for. Algorithms that need no types use PLAIN. */
    enum Type { PLAIN, HELLO, STORE, ACK, DELIVER, CONSUMED, GOSSIP, RECORD_STORE, RECORD_ACK, RECORD, FIND, FOUND }

    static final long[] NO_ADDRESSES = new long[0];
    static final int[] NO_MESSAGES = new int[0];

    static Payload plain(long[] addresses, int[] messages) {
        return new Payload(Type.PLAIN, addresses, messages, NO_MESSAGES);
    }

    static Payload of(Type type) {
        return new Payload(type, NO_ADDRESSES, NO_MESSAGES, NO_MESSAGES);
    }
}

record Packet(long from, long to, Payload payload) {}

/**
 * The delivery rules of PROBLEM.md. Time here is in ticks: one tick is one
 * hop of a packet, and a round of device states has params.ticksPerRound
 * ticks. A packet sent in tick t arrives in t + 1 if the receiver is online
 * at that address and its NAT lets the sender in.
 */
final class Network {
    private final Scenario scenario;
    private final Params params;
    private final List<Map<Long, Integer>> lastSentTo = new ArrayList<>();
    private final List<Map<Long, int[]>> tcp = new ArrayList<>(); // open address -> {session, last tick}
    private List<Packet> inFlight = new ArrayList<>();
    private List<Packet> late = new ArrayList<>(); // arrive one tick later than usual
    private final java.util.Random random;

    final Radio radio;
    final int[] delivered;
    final long[] packetsSent;
    final long[] packetsByType = new long[Payload.Type.values().length];
    final long[] receivedByOpen = new long[Payload.Type.values().length]; // packets that arrived at open nodes
    long bytesSentByOpen, bytesReceivedByOpen; // honest open nodes only, sizes from size()
    private final java.io.PrintStream trace;

    Network(Scenario scenario, java.io.PrintStream trace) {
        this.trace = trace;
        this.scenario = scenario;
        this.params = scenario.params;
        this.radio = new Radio(scenario);
        this.random = new java.util.Random(params.seed * 31 + 7);
        this.delivered = new int[scenario.messages.size()];
        java.util.Arrays.fill(delivered, -1);
        this.packetsSent = new long[params.nodes];
        for (int v = 0; v < params.nodes; v++) {
            lastSentTo.add(new HashMap<>());
            tcp.add(new HashMap<>());
        }
    }

    long addressOf(int node, int round) {
        return Address.of(node, scenario.session[round][node]);
    }

    private int round(int tick) {
        return tick / params.ticksPerRound;
    }

    /** Sends a packet in tick t from an online node. */
    void send(int from, int t, long to, Payload payload, boolean overTcp) {
        packetsSent[from]++;
        if (!scenario.adversary[from]) {
            packetsByType[payload.type().ordinal()]++;
            if (scenario.nat[round(t)][from] == Nat.OPEN) {
                bytesSentByOpen += size(payload);
            }
        }
        radio.touch(from, t);
        if (traced(from, Address.node(to))) {
            trace.printf("t=%d send %s -> %s%s %s msgs=%s rcpt=%s%n", t, name(addressOf(from, round(t))), name(to),
                    overTcp ? " (tcp)" : "", payload.type(), java.util.Arrays.toString(payload.messages()),
                    java.util.Arrays.toString(payload.recipients()));
        }
        if (overTcp && scenario.nat[round(t)][from] != Nat.OPEN && Address.isOpen(to)) {
            tcp.get(from).put(to, new int[] {scenario.session[round(t)][from], t});
        } else {
            lastSentTo.get(from).put(to, t);
        }
        if (random.nextDouble() < params.loss) {
            return;
        }
        Packet packet = new Packet(addressOf(from, round(t)), to, payload);
        (random.nextDouble() < params.late ? late : inFlight).add(packet);
    }

    /** Delivers the packets sent in tick t - 1 and returns each node's inbox. */
    List<List<Packet>> arrivals(int t) {
        List<List<Packet>> inbox = new ArrayList<>();
        for (int v = 0; v < params.nodes; v++) {
            inbox.add(new ArrayList<>());
        }
        for (Packet p : inFlight) {
            int v = Address.node(p.to());
            if (accepts(v, t, p)) {
                inbox.get(v).add(p);
                if (Address.isOpen(p.to()) && !scenario.adversary[v]) {
                    receivedByOpen[p.payload().type().ordinal()]++;
                    bytesReceivedByOpen += size(p.payload());
                }
                radio.touch(v, t);
                for (int id : p.payload().messages()) {
                    if (scenario.messages.get(id).to() == v && delivered[id] < 0) {
                        delivered[id] = t;
                    }
                }
            }
        }
        inFlight = late;
        late = new ArrayList<>();
        return inbox;
    }

    private boolean accepts(int v, int t, Packet p) {
        String refusal = refusal(v, t, p);
        if (traced(Address.node(p.from()), v)) {
            trace.printf("  t=%d %s -> %s %s%n", t, name(p.from()), name(p.to()),
                    refusal == null ? "arrived" : "dropped: " + refusal);
        }
        return refusal == null;
    }

    /** Why the receiver does not accept the packet, or null if it does. */
    private String refusal(int v, int t, Packet p) {
        if (!scenario.online[round(t)][v]) {
            return "receiver offline";
        }
        if (Address.of(v, scenario.session[round(t)][v]) != p.to()) {
            return "old address";
        }
        Nat nat = scenario.nat[round(t)][v];
        if (nat == Nat.OPEN) {
            return null;
        }
        boolean fromOpen = Address.isOpen(p.from());
        if (fromOpen && hasTcp(v, p.from(), t)) {
            return null;
        }
        if (nat == Nat.SYMMETRIC && !fromOpen) {
            return "symmetric NAT accepts only open nodes";
        }
        Integer sent = lastSentTo.get(v).get(p.from());
        if (sent == null || t - sent > params.holeRounds() * params.ticksPerRound) {
            return "no NAT hole";
        }
        return null;
    }

    private boolean traced(int a, int b) {
        if (trace == null) {
            return false;
        }
        java.util.Set<Integer> only = params.traceNodes;
        return only.isEmpty() || only.contains(a) || only.contains(b);
    }

    /**
     * Bytes on the wire, by assumption: 28 for the IP and UDP headers, 96 for the
     * sender's key and signature, 50 for each address with its node key, 1000
     * for each message carried (text, encryption, padding), 4 for each other
     * number, such as a message id in an acknowledgement.
     */
    static int size(Payload p) {
        boolean carries = switch (p.type()) {
            case PLAIN, STORE, DELIVER -> true;
            default -> false;
        };
        int perMessage = carries ? 1000 : 4;
        return 28 + 96 + 50 * p.addresses().length + perMessage * p.messages().length + 4 * p.recipients().length;
    }

    static String name(long address) {
        return "n" + Address.node(address) + "." + (Address.isOpen(address) ? "open" : "") + "s" + (address & 0x7FFFF);
    }

    private boolean hasTcp(int v, long open, int t) {
        int[] connection = tcp.get(v).get(open);
        return connection != null
                && connection[0] == scenario.session[round(t)][v]
                && t - connection[1] <= params.tcpRounds() * params.ticksPerRound;
    }
}
