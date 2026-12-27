package mesh.direct;

import java.io.IOException;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.UnknownHostException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.LongSupplier;

/**
 * The network thread: direct UDP paths to peers, and the clock that drives
 * mailboxes, channels, the relay and the brokers.
 *
 * In a local network peers find each other by broadcast. Over the Internet
 * each side needs the other's outside UDP address; both then send to each
 * other at once, which opens a way through most NATs. We learn our own
 * address from an open node (see UdpAddress) and tell it to friends inside
 * Chat packets, which travel through mailbox nodes or, as a last resort,
 * brokers (see Rendezvous).
 */
final class Net extends Thread {
    static final int PORT = 42187; // broadcast in the local network
    private static final InetAddress BROADCAST = broadcastAddress();
    private static final long DIRECT_FRESH_MS = 9_000; // a path is live if a packet came this recently
    private static final long EARLY_DATA_GAP_MS = 250;
    private static final long HELLO_MS = 2_500; // to a peer without a live path
    private static final int MAX_QUICK_QUESTIONS = 8; // to open nodes, for our address
    private static final long RETRY_MS = 750; // of an unacknowledged item on a live path
    private static final long KEEPALIVE_MS = 2_700; // on a live path with nothing to send

    /** Only time and datagram I/O are replaced in the virtual run. */
    interface Datagrams {
        void send(byte[] payload, InetSocketAddress destination);
    }

    /** What we know about reaching one peer directly. */
    static class Path {
        InetSocketAddress direct; // where its last direct packet came from
        long directAt;
        List<InetSocketAddress> probes = new ArrayList<>(); // where it says it can be reached
        long probeUntil;
        long next; // when to send on the live path again
        long discovery; // when to say hello again
        boolean reply; // it sent an item, answer soon
        boolean routeChanged;
        int lastDirectHead;
        long earlyAfter;

        boolean directFresh(long t) {
            return direct != null && t - directAt < DIRECT_FRESH_MS;
        }
    }

    /** What stays true about a peer when our own network changes. */
    private static final class Conversation {
        long talkedAt = Long.MIN_VALUE / 2; // an item or an acknowledgement moved, either way
        UdpAddress.Told told = new UdpAddress.Told(); // the latest addresses from the peer
    }

    /** Our outside address in one address family, as open nodes see it. */
    private static final class Outside {
        final int addressLength; // 4 or 16
        InetSocketAddress address;
        byte[] transaction; // of the question that has no answer yet
        int node; // which node to ask; the next one after no answer
        int silent; // questions in a row without an answer
        long askAt;

        Outside(int addressLength) {
            this.addressLength = addressLength;
        }
    }

    final Chat chat;
    private final LongSupplier clock;
    private final Datagrams virtual;
    private final Rendezvous rendezvous;
    volatile boolean stop, dirty = true; // dirty: open the sockets again
    final Map<String, Path> paths = new HashMap<>(); // forgotten when our network changes
    private final Map<String, Conversation> conversations = new HashMap<>();
    private volatile DatagramSocket udp;
    private DatagramSocket lan;
    private Outside[] outside = {};
    private List<InetSocketAddress> local = new ArrayList<>(); // public addresses of our own interfaces

    Net(Chat c) {
        this(c, () -> System.nanoTime() / 1000000, null);
    }

    Net(Chat c, LongSupplier clock, Datagrams virtual) {
        super("mesh-network");
        chat = c;
        this.clock = clock;
        this.virtual = virtual;
        rendezvous = virtual == null ? new Rendezvous(c) : null;
        setDaemon(true);
    }

    private static InetAddress broadcastAddress() {
        try {
            return InetAddress.getByAddress(new byte[]{-1, -1, -1, -1});
        } catch (UnknownHostException e) {
            throw new AssertionError(e);
        }
    }

    void reset() {
        dirty = true;
    }

    void shutdown() {
        stop = true;
        interrupt();
    }

    long now() {
        return clock.getAsLong();
    }

    long timestamp() {
        return virtual == null ? System.currentTimeMillis() : now();
    }

    Path path(String id) {
        return paths.computeIfAbsent(id, k -> new Path());
    }

    // ---- Opening and closing ------------------------------------------------------------

    private void cleanup() {
        if (udp != null) {
            udp.close();
        }
        if (lan != null) {
            lan.close();
        }
        if (rendezvous != null) {
            rendezvous.close();
        }
        udp = null;
        lan = null;
        paths.clear();
        outside = new Outside[]{new Outside(4), new Outside(16)};
        local = new ArrayList<>();
    }

    private void open() throws Exception {
        cleanup();
        dirty = false;
        chat.mailboxes.networkChanged();
        for (Chat.Peer p : chat.peers.values()) {
            p.state = "Нет связи";
        }
        if (chat.me == null || chat.type.equals("OFFLINE")) {
            return;
        }
        if (virtual != null) {
            if (chat.web) {
                throw new IllegalStateException("Virtual transport is LAN-only");
            }
            chat.log("UDP_OPEN");
            return;
        }
        udp = new DatagramSocket();
        udp.setBroadcast(true);
        udp.setSoTimeout(90);
        try {
            lan = new DatagramSocket(null);
            lan.setReuseAddress(true);
            lan.bind(new InetSocketAddress(PORT));
            lan.setSoTimeout(20);
        } catch (Exception e) {
            if (lan != null) {
                lan.close();
            }
            lan = null;
            chat.log("LAN_BIND_ERROR");
        }
        if (chat.web) {
            local = UdpAddress.local(udp.getLocalPort());
            for (Map.Entry<String, Conversation> c : conversations.entrySet()) {
                if (talking(c.getKey()) && isRecent(c.getValue().told)) {
                    probe(path(c.getKey()), c.getValue().told); // the peer has not moved, only we have
                }
            }
        }
        chat.log("UDP_OPEN");
    }

    // ---- Our own address ------------------------------------------------------------------

    /** Our outside addresses, the ones open nodes see first; empty if we know none. */
    private Set<InetSocketAddress> addresses() {
        Set<InetSocketAddress> out = new LinkedHashSet<>();
        for (Outside o : outside) {
            if (o.address != null) {
                out.add(o.address);
            }
        }
        out.addAll(local);
        return out;
    }

    /** For a Chat packet: our addresses and the time, or "". */
    String addressesToTell() {
        return UdpAddress.write(addresses(), timestamp());
    }

    /** Changes when our addresses do. */
    String addressKey() {
        return UdpAddress.write(addresses(), 0);
    }

    /** Asks one open node. Asking often also keeps our NAT mapping open. */
    private void askAddress(Outside o) {
        List<InetSocketAddress> family = new ArrayList<>();
        for (InetSocketAddress node : chat.mailboxes.addressNodes()) {
            if (node.getAddress().getAddress().length == o.addressLength) {
                family.add(node);
            }
        }
        if (o.transaction != null) {
            o.node++; // the last one did not answer
            o.silent++;
        }
        // Go through a few nodes quickly, then slow down: this family may not work here at all.
        o.askAt = now() + (o.silent < MAX_QUICK_QUESTIONS ? HELLO_MS : chat.settings.addressEveryMs);
        if (family.isEmpty()) {
            return;
        }
        o.transaction = Identity.random(12);
        send(UdpAddress.question(o.transaction), family.get(o.node % family.size()));
    }

    private void learnAddress(byte[] answer) {
        for (Outside o : outside) {
            if (o.transaction == null || !Arrays.equals(o.transaction, UdpAddress.transactionOf(answer))) {
                continue;
            }
            o.transaction = null;
            o.silent = 0;
            o.askAt = now() + chat.settings.addressEveryMs;
            InetSocketAddress seen = UdpAddress.addressIn(answer);
            if (seen != null && UdpAddress.isPublic(seen.getAddress()) && !seen.equals(o.address)) {
                o.address = seen;
                chat.log("ADDRESS_CHANGED v" + (seen.getAddress().getAddress().length == 4 ? 4 : 6));
            }
        }
    }

    // ---- What peers tell us -----------------------------------------------------------------

    /**
     * An authentic packet from a peer, by any route. `told` is where the peer
     * says it can be reached. A packet from a mailbox may be days old, so its
     * addresses count only if they are recent.
     */
    void seen(String id, String told, String route, boolean data) {
        Path p = path(id);
        if (data) {
            p.reply = true;
        }
        if (!chat.web || told.isEmpty()) {
            return;
        }
        UdpAddress.Told t = UdpAddress.read(told);
        boolean live = route.equals("UDP") || route.equals("LAN");
        Conversation c = conversation(id);
        boolean older = t.time < c.told.time; // items from a mailbox may come out of order
        if (t.addresses.isEmpty() || !live && (older || !isRecent(t))) {
            return;
        }
        c.told = t;
        probe(p, t); // even while a direct path looks live: if the peer has moved, it is dead already
    }

    private boolean isRecent(UdpAddress.Told t) {
        return Math.abs(timestamp() - t.time) < chat.settings.addressFreshMs;
    }

    private void probe(Path p, UdpAddress.Told t) {
        if (!t.addresses.equals(p.probes) || now() >= p.probeUntil) {
            p.discovery = 0; // try at once: the other side is likely trying right now
        }
        p.probes = t.addresses;
        p.probeUntil = now() + chat.settings.punchMs;
    }

    private Conversation conversation(String id) {
        return conversations.computeIfAbsent(id, k -> new Conversation());
    }

    void forget(String id) {
        paths.remove(id);
        conversations.remove(id);
        if (rendezvous != null) {
            rendezvous.forget(id);
        }
    }

    /** The conversation moves: this is when a direct path is worth looking for. */
    void talked(String id) {
        conversation(id).talkedAt = now();
    }

    boolean talking(String id) {
        Conversation c = conversations.get(id);
        return c != null && now() - c.talkedAt < chat.settings.talkingMs;
    }

    // ---- Datagrams ------------------------------------------------------------------------------

    private void receive(DatagramSocket socket) {
        if (socket == null) {
            return;
        }
        try {
            DatagramPacket packet = new DatagramPacket(new byte[Chat.MAX_PACKET + 1], Chat.MAX_PACKET + 1);
            socket.receive(packet);
            byte[] b = Arrays.copyOf(packet.getData(), packet.getLength());
            onDatagram(b, (InetSocketAddress) packet.getSocketAddress(), socket == lan);
        } catch (Exception ignored) {
            // A timeout, or not a packet for us.
        }
    }

    String onDatagram(byte[] bytes, InetSocketAddress from, boolean broadcast) throws Exception {
        synchronized (chat) {
            if (dirty || stop || chat.me == null || chat.type.equals("OFFLINE")) {
                return null;
            }
            if (UdpAddress.isAnswer(bytes)) {
                learnAddress(bytes);
                return null;
            }
            String id = chat.accept(bytes, broadcast ? "LAN" : "UDP");
            if (id == null) {
                return null;
            }
            // An authenticated inner packet says nothing about the original sender's network address.
            if (id.startsWith("!")) {
                return id.substring(1);
            }
            Path p = path(id);
            long t = now();
            if (!p.directFresh(t) || !from.equals(p.direct)) {
                p.routeChanged = true;
            }
            p.direct = from;
            p.directAt = t;
            if (broadcast) {
                p.reply = true;
            }
            return id;
        }
    }

    private void send(byte[] b, InetSocketAddress to) {
        if (virtual != null) {
            virtual.send(b, to);
            return;
        }
        try {
            udp.send(new DatagramPacket(b, b.length, to));
        } catch (IOException ignored) {
            // No route right now; everything here is repeated.
        }
    }

    /** For PeerRelay: on the live path, or by broadcast. */
    void relaySend(Identity to, byte[] bytes) throws Exception {
        if (bytes.length > Chat.MAX_PACKET) {
            throw new IOException("Relay packet too large");
        }
        Path familiar = paths.get(to.id);
        if (chat.relay != null && chat.relay.compact && familiar != null && familiar.direct != null
                && now() - familiar.directAt < 1600) {
            send(bytes, familiar.direct);
        } else {
            send(bytes, new InetSocketAddress(BROADCAST, PORT));
        }
    }

    // ---- The clock --------------------------------------------------------------------------------

    private void tick(String id) throws Exception {
        Chat.Peer peer = chat.peers.get(id);
        Path p = path(id);
        long t = now();
        boolean direct = p.directFresh(t);
        boolean waiting = peer.sent.size() > peer.ack;
        showState(peer, direct);
        if (t >= p.discovery) {
            if (!direct) {
                sayHello(id, p, t);
            }
            p.discovery = t + HELLO_MS;
        }
        int head = waiting ? peer.ack + 1 : 0;
        boolean due = p.reply || t >= p.next;
        // Advance an existing send timer after new work or an observed path change.
        boolean early = direct && waiting && t >= p.earlyAfter && (head != p.lastDirectHead || p.routeChanged);
        if (!due && !early) {
            return;
        }
        if (direct) {
            send(chat.packet(id, true), p.direct);
            p.lastDirectHead = head;
            p.routeChanged = false;
            if (waiting) {
                p.earlyAfter = t + EARLY_DATA_GAP_MS;
            }
        }
        p.next = t + (waiting ? RETRY_MS : KEEPALIVE_MS);
        p.reply = false;
    }

    private void sayHello(String id, Path p, long t) throws Exception {
        byte[] hello = chat.packet(id, false);
        send(hello, new InetSocketAddress(BROADCAST, PORT));
        if (t < p.probeUntil) {
            for (InetSocketAddress probe : p.probes) {
                send(hello, probe);
            }
        }
        if (p.direct != null) {
            send(hello, p.direct);
        }
    }

    private void showState(Chat.Peer peer, boolean direct) {
        String id = peer.who.id;
        String state = direct ? "Напрямую · UDP"
                : chat.mailboxes.knowsMailboxOf(id) ? "Через почтовые узлы"
                : chat.web ? "Ищем связь…" : "Поиск в локальной сети";
        if (!peer.state.equals(state)) {
            peer.state = state;
            chat.log("PATH p" + chat.index(id) + " " + state);
        }
    }

    private void tickAll() throws Exception {
        if (dirty || stop) {
            return;
        }
        for (Outside o : outside) {
            if (chat.web && now() >= o.askAt) {
                askAddress(o);
            }
        }
        for (String id : chat.ids()) {
            tick(id);
        }
        chat.renewKeys();
        chat.mailboxes.tick();
        if (chat.web && rendezvous != null) {
            rendezvous.tick(now()); // after mailboxes: they say whether we need the brokers
        }
        if (chat.relay != null) {
            chat.relay.tick();
        }
    }

    void pump() throws Exception {
        pump(null);
    }

    /** Hook for virtual-network counterfactuals, after reconnect clears cached paths. */
    void pump(Runnable beforeTick) throws Exception {
        if (virtual == null) {
            throw new IllegalStateException("Production transport is threaded");
        }
        synchronized (chat) {
            if (stop) {
                return;
            }
            if (dirty) {
                open();
            }
            if (chat.me != null && !chat.type.equals("OFFLINE")) {
                if (beforeTick != null) {
                    beforeTick.run();
                }
                tickAll();
            }
        }
    }

    @Override
    public void run() {
        try {
            while (!stop) {
                try {
                    synchronized (chat) {
                        if (dirty) {
                            open();
                        }
                    }
                    if (udp == null) {
                        Thread.sleep(150);
                        continue;
                    }
                    receive(udp);
                    receive(lan);
                    synchronized (chat) {
                        tickAll();
                    }
                } catch (InterruptedException e) {
                    return;
                } catch (Exception e) {
                    chat.log("RETRY " + e.getClass().getSimpleName());
                    dirty = true;
                    Thread.sleep(1500);
                }
            }
        } catch (InterruptedException e) {
            // stopped
        } finally {
            cleanup();
            synchronized (chat) {
                chat.mailboxes.stop();
            }
        }
    }
}
