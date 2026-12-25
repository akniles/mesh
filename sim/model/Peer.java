package mesh.model;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** What a node knows about itself. The algorithm may use nothing else about the world. */
record Context(int tick, long address, Nat nat, Kind kind, State state, boolean newSession, boolean justOnline) {}

/** Collects the packets a node sends in one round. */
final class Outbox {
    record Send(long to, Payload payload, boolean overTcp) {}

    final List<Send> sends = new ArrayList<>();

    void send(long to, Payload payload) {
        if (to == 0) {
            return; // no address known
        }
        sends.add(new Send(to, payload, false));
    }

    void sendTcp(long to, Payload payload) {
        if (to == 0) {
            return;
        }
        sends.add(new Send(to, payload, true));
    }
}

/**
 * One node running an algorithm. The same class runs on every node, and its
 * fields are the node's disk: it survives going offline.
 */
abstract class Peer {
    protected final int me;

    /**
     * The open addresses this node has learned, one per node. A node can be
     * open at home and at work with different addresses, so we keep the newest
     * one we heard of, and the one a node last wrote to us from.
     */
    private final Map<Integer, Long> openAddress = new HashMap<>();

    Peer(int me) {
        this.me = me;
    }

    /** Remembers an address if it is open. Returns true if it is. */
    protected boolean learnOpen(long address) {
        if (!Address.isOpen(address)) {
            return false;
        }
        openAddress.merge(Address.node(address), address, Math::max);
        return true;
    }

    /** A packet came from this address: it is where the node is now. */
    protected void heardFromAddress(long address) {
        if (Address.isOpen(address)) {
            openAddress.put(Address.node(address), address);
        }
    }

    /** The open address we know for a node, or 0 if none. */
    protected long openAddressOf(int node) {
        return openAddress.getOrDefault(node, 0L);
    }

    protected long[] openAddresses(java.util.Collection<Integer> nodes) {
        return nodes.stream().mapToLong(this::openAddressOf).filter(a -> a != 0).toArray();
    }

    /** A friend gave us their key and current address. */
    abstract void friendAdded(int friend, long address);

    /** The user wrote a message to a friend. */
    abstract void messageWritten(int id, int to);

    /** What two new friends tell each other in person, besides their addresses. */
    record Introduction(long[] mailboxes, long[] known) {
        static final Introduction NONE = new Introduction(Payload.NO_ADDRESSES, Payload.NO_ADDRESSES);
    }

    Introduction introduction() {
        return Introduction.NONE;
    }

    void introduced(int friend, Introduction introduction) { }

    /** A one-line summary of the node's state, for traces. */
    String describe() {
        return "";
    }

    /** Called every round in which the node is online. */
    abstract void step(int round, Context context, List<Packet> inbox, Outbox outbox);
}

/**
 * The ceiling. Every online node sends everything it knows to every address
 * it knows, over UDP and also over TCP to open nodes. No cost limit.
 */
final class Flooding extends Peer {
    private final Set<Long> addresses = new HashSet<>(); // every address ever learned, dead ones too
    private final Set<Integer> messages = new HashSet<>();

    Flooding(int me) {
        super(me);
    }

    @Override
    void friendAdded(int friend, long address) {
        remember(address);
    }

    @Override
    void messageWritten(int id, int to) {
        messages.add(id);
    }

    /** The ceiling knows at least as much as anyone: new friends hand over everything. */
    @Override
    Introduction introduction() {
        return new Introduction(Payload.NO_ADDRESSES, addresses.stream().mapToLong(Long::longValue).toArray());
    }

    @Override
    void introduced(int friend, Introduction introduction) {
        for (long a : introduction.known()) {
            remember(a);
        }
    }

    /** A node can come back to an old address, home or work, so nothing is forgotten. */
    private void remember(long address) {
        addresses.add(address);
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        for (Packet p : inbox) {
            remember(p.from());
            for (long a : p.payload().addresses()) {
                remember(a);
            }
            for (int id : p.payload().messages()) {
                messages.add(id);
            }
        }
        Payload payload = Payload.plain(
                addresses.stream().mapToLong(Long::longValue).toArray(),
                messages.stream().mapToInt(Integer::intValue).toArray());
        for (long to : addresses) {
            if (Address.node(to) == me) {
                continue;
            }
            outbox.send(to, payload);
            if (context.nat() != Nat.OPEN && Address.isOpen(to)) {
                outbox.sendTcp(to, payload);
            }
        }
    }
}

/** An adversary node in algorithms that have no mailboxes to attack: it just does nothing. */
final class Silent extends Peer {
    Silent(int me) {
        super(me);
    }

    @Override
    void friendAdded(int friend, long address) { }

    @Override
    void messageWritten(int id, int to) { }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) { }
}

/**
 * The simplest possible algorithm: talk to each friend at the address they
 * gave when you became friends, and never learn a new one. It shows what
 * happens when nothing discovers addresses after they change.
 */
final class DirectOnly extends Peer {
    private int lastRound = -1;
    private final Map<Integer, Long> friends = new HashMap<>();
    private final Map<Integer, List<Integer>> outgoing = new HashMap<>();

    DirectOnly(int me) {
        super(me);
    }

    @Override
    void friendAdded(int friend, long address) {
        friends.put(friend, address);
    }

    @Override
    void messageWritten(int id, int to) {
        outgoing.computeIfAbsent(to, k -> new ArrayList<>()).add(id);
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        if (round == lastRound) {
            return; // once per round, not once per tick
        }
        lastRound = round;
        for (Map.Entry<Integer, Long> friend : friends.entrySet()) {
            List<Integer> pending = outgoing.getOrDefault(friend.getKey(), List.of());
            Payload payload = Payload.plain(new long[0], pending.stream().mapToInt(Integer::intValue).toArray());
            outbox.send(friend.getValue(), payload);
        }
    }
}
