package mesh.core;

import java.io.File;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * The smallest app on top of a Node, for the simulators: it sends lines of
 * text and keeps them in memory. The messenger is not needed here, so the
 * simulators show at the same time that the core works without it.
 */
final class SimApp implements Node.App {
    private static final class Item {
        final long time;
        final byte[] bytes;

        Item(long time, byte[] bytes) {
            this.time = time;
            this.bytes = bytes;
        }
    }

    /** What a real app would have on the disk; a restarted SimApp gets it from the one before. */
    static final class Memory {
        private final Map<String, List<Item>> written = new HashMap<>(), received = new HashMap<>();
    }

    final Node node;
    final Net net;
    final Map<String, Node.Peer> peers;
    private final Memory memory;

    SimApp(File dir, Function<Node, Net> transport, Memory memory) throws Exception {
        this.memory = memory;
        node = new Node(dir, this, new Settings(), transport, Vault.UNPROTECTED, null);
        net = node.net;
        peers = node.peers;
        node.start(false);
    }

    private static List<Item> of(Map<String, List<Item>> items, Node.Peer peer) {
        return items.computeIfAbsent(peer.who.id, id -> new ArrayList<>());
    }

    // ---- What the simulators ask -----------------------------------------------------

    /** Null until setup(). */
    Identity me() {
        return node.me();
    }

    void setup(String name) throws Exception {
        node.setup(name, false);
    }

    void send(String id, String text) {
        of(memory.written, peers.get(id)).add(new Item(node.timestamp(), Identity.utf(text)));
    }

    void close() {
        node.close();
    }

    // ---- What the node asks ------------------------------------------------------------

    @Override
    public int written(Node.Peer to) {
        return of(memory.written, to).size();
    }

    @Override
    public byte[] item(Node.Peer to, int number) {
        return of(memory.written, to).get(number - 1).bytes;
    }

    @Override
    public long writtenAt(Node.Peer to, int number) {
        return of(memory.written, to).get(number - 1).time;
    }

    @Override
    public int received(Node.Peer from) {
        return of(memory.received, from).size();
    }

    @Override
    public boolean receive(Node.Peer from, int number, long time, byte[] item, String route) {
        of(memory.received, from).add(new Item(time, item));
        return true;
    }

    @Override
    public void acknowledged(Node.Peer by, int before) {
    }

    @Override
    public void came(Node.Peer peer, boolean invited) {
    }

    @Override
    public void forgotten(Node.Peer peer) {
        memory.written.remove(peer.who.id);
        memory.received.remove(peer.who.id);
    }
}
