package mesh.core;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.net.InetSocketAddress;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.BlockingQueue;

/**
 * Offline delivery through mailboxes on other users' devices. How it works
 * and why is in MAILBOXES.md.
 *
 * This layer moves numbered, sealed
 * items from a sender to a recipient's mailbox nodes and on to the
 * recipient; Host says which items are still unacknowledged and seals them.
 *
 * Every method runs on the Net thread under Node's lock. TCP threads only put
 * frames into a queue.
 */
public final class Mailboxes {

    /** What the mailbox layer needs from the node. */
    interface Host {
        /** Null until the user has a profile. */
        Identity identity();

        /** Internet mode is on and some network is up. */
        boolean online();

        /** On mobile data. */
        boolean metered();

        /** Monotonic milliseconds, for timers. */
        long now();

        /** Wall clock milliseconds, for anything other devices see. */
        long wall();

        void log(String event);

        /** A short name for a friend in logs, without its id. */
        String label(String friend);

        List<String> friends();

        /** Also true for strangers who wait for an answer: we will need their mailboxes if the user accepts them. */
        boolean knows(String peer);

        /** Items the friend has not acknowledged, oldest first. Numbers start at 1. */
        List<Unacknowledged> unacknowledged(String friend);

        /** Changes whenever there is something new to acknowledge to the friend, or an item we cannot read. */
        String acknowledgement(String friend);

        /** Item `number` sealed for the friend; item 0 carries only our acknowledgement and record. */
        byte[] seal(String friend, int number) throws Exception;

        /** True if the mailbox may forget the packet: taken now, taken before, or not ours. False if too early. */
        boolean takeFromMailbox(byte[] packet);

        /** The friend's address if a direct path works right now, or null. */
        InetSocketAddress liveDirectPath(String friend);

        /** Changes when our outside UDP addresses do. Every sealed item carries them. */
        String addresses();

        /** Messages went either way lately, so a direct path to the friend is worth having. */
        boolean talking(String friend);
    }

    /**
     * One more service on the same open nodes and connections, for example the
     * channels of the messenger. It works between devices that both have it.
     */
    public interface Extension {
        /** On every tick while we are in the Internet mode. `now` is Mailboxes.now(). */
        void tick(long now) throws Exception;

        /** A frame of a type that is not ours; its signature has been checked. `reply` goes back the way it came. */
        void handle(OverlayPacket packet, String from, DataInputStream in, Reply reply) throws Exception;
    }

    public interface Reply {
        void send(byte[] frame);
    }

    static final class Unacknowledged {
        final int number;
        final long written; // wall clock

        Unacknowledged(int number, long written) {
            this.number = number;
            this.written = written;
        }
    }

    /** A mailbox node: ours, a friend's, or a former one of ours. */
    public static final class Box {
        final byte[] id;
        public final String name;
        InetSocketAddress address; // null for this device itself
        TcpLinks.Link link;
        long greetedAt; // when we last sent HELLO, monotonic
        long answeredAt; // when it last answered, monotonic; 0 if never
        long forgetAt; // former boxes only, wall clock

        Box(byte[] id, InetSocketAddress address) {
            this.id = id;
            this.name = Identity.b64(id);
            this.address = address;
        }

        /** Null for this device itself. */
        public InetSocketAddress address() {
            return address;
        }

        boolean waiting() {
            return greetedAt > answeredAt;
        }
    }

    /** One item we are leaving with a friend's mailbox nodes. */
    static final class Deposit {
        final String friend;
        final int number;
        final byte[] packet;
        final Set<String> confirmed = new HashSet<>();
        int attempts;
        long redepositAt; // when to deposit again although every mailbox confirmed it; 0 until all did
        long nextTry;

        Deposit(String friend, int number, byte[] packet) {
            this.friend = friend;
            this.number = number;
            this.packet = packet;
        }
    }

    /** A recipient that greeted us while we keep its mail. */
    static final class Client {
        TcpLinks.Link link;
        long greetedAt;
        List<Box> siblings = new ArrayList<>();
    }

    private static final class Incoming {
        final byte[] frame;
        final TcpLinks.Link link;

        Incoming(byte[] frame, TcpLinks.Link link) {
            this.frame = frame;
            this.link = link;
        }
    }

    // Wire and file format, not tuning.
    private static final String FILE = "mailboxes-v1";
    private static final int BLOCK = 'M';
    private static final int BLOCK_VERSION = 1;
    private static final int MAX_BOXES = 16;
    private static final long SAVE_MS = 5_000;
    private static final long DIAL_INTERVAL_MS = 60_000;
    private static final long HELLO_GAP_MS = 5_000;
    private static final int MAX_HELD = 64; // items that came before the one they follow; about 256 KB at most

    private final Host host;
    private final Settings settings;
    private final ProfileFiles files;
    private final TcpLinks links;
    private final BlockingQueue<Incoming> queue = new ArrayBlockingQueue<>(512);
    private final Random random = new Random();
    private Contacts contacts;
    final MailStore store;

    /** Tests turn this on without the app's Internet mode, which also uses brokers. */
    volatile boolean forceOn;

    private Extension extension; // or null
    private long lastGreet; // when we last greeted our mailbox nodes

    // This device's own state.
    private boolean running;
    private boolean open;
    private InetSocketAddress myAddress; // public, when open
    private long probeNonce;
    private long probeDeadline;
    private long lastProbe = Long.MIN_VALUE / 2;
    private final Map<String, Box> mine = new LinkedHashMap<>();
    private final List<Box> announced = new ArrayList<>();
    private int announcedVersion;
    private final Map<String, Box> former = new LinkedHashMap<>();
    private final Set<String> tried = new HashSet<>(); // candidates that did not answer lately
    private long triedSince;
    private List<Contacts.Contact> sample = new ArrayList<>();
    private long sampleAt = Long.MIN_VALUE / 2;

    // A mailbox sends items one per MAIL, in the order they reached it, which may not be the order they were
    // written. An item after a gap is kept here and taken once the missing one arrives.
    private final List<byte[]> held = new ArrayList<>();

    // As a sender.
    private final Map<String, List<Box>> friendBoxes = new HashMap<>();
    private final Map<String, Deposit> deposits = new LinkedHashMap<>(); // friend + ":" + number
    private final Map<String, String> stateDeposited = new HashMap<>(); // what item 0 last carried, per friend
    private final Map<String, String> addressesDeposited = new HashMap<>(); // our UDP addresses the friend has, per friend
    private final Map<String, Long> addressesDepositedAt = new HashMap<>();
    private final Map<String, TcpLinks.Link> requestLinks = new HashMap<>();

    // As a mailbox.
    private final Map<String, Client> clients = new HashMap<>();
    private final Map<String, Long> dialed = new HashMap<>(); // ip or friend -> when we last sent a PROBE
    private final UdpAddress.Server addressServer = new UdpAddress.Server(); // works while we are open

    private boolean dirty;
    private boolean loaded;
    private boolean localMail; // new mail for this device as its own mailbox node
    private long lastLocal;
    private final List<Runnable> promised = new ArrayList<>(); // STORED answers waiting for the save
    private long lastSave;

    Mailboxes(Host host, Settings settings, ProfileFiles files) {
        this.host = host;
        this.files = files;
        this.settings = settings;
        this.store = new MailStore(settings);
        this.links = new TcpLinks((frame, link) -> queue.offer(new Incoming(frame, link)), host::now, settings);
    }

    /** Before the node starts. */
    public void extend(Extension extension) {
        this.extension = extension;
    }

    private Identity me() {
        return host.identity();
    }

    private String myName() {
        return me().id;
    }

    private byte[] myId() {
        return Identity.decode(me().id);
    }

    boolean isOpen() {
        return open;
    }

    /** At least one node keeps our mail right now, so friends who have our record can reach us. */
    boolean reachable() {
        for (Box box : mine.values()) {
            if (box.answeredAt > 0) {
                return true;
            }
        }
        return false;
    }

    /** At least one of the friend's mailbox nodes confirmed that it keeps this item. */
    boolean isStored(String friend, int number) {
        Deposit d = deposits.get(friend + ":" + number);
        return d != null && !d.confirmed.isEmpty();
    }

    /** Open nodes to ask for our outside address, the most likely to answer first. */
    List<InetSocketAddress> addressNodes() {
        Set<InetSocketAddress> out = new LinkedHashSet<>();
        for (Box box : mine.values()) {
            if (box.address != null && box.answeredAt > 0) {
                out.add(box.address);
            }
        }
        if (contacts != null) {
            List<Contacts.Contact> known = new ArrayList<>(contacts.all());
            known.sort(Comparator.comparingInt(c -> c.fails));
            for (Contacts.Contact c : known) {
                out.add(c.address);
            }
        }
        return new ArrayList<>(out);
    }

    boolean knowsMailboxOf(String friend) {
        return running && boxesOf(friend) > 0;
    }

    /** How many mailbox nodes of this friend we know. */
    int boxesOf(String friend) {
        List<Box> boxes = friendBoxes.get(friend);
        return boxes == null ? 0 : boxes.size();
    }

    /** The mailbox nodes friends know about, with addresses; ourselves included while open. */
    public List<Box> announcedNodes() {
        return new ArrayList<>(announced);
    }

    /** True if this recipient keeps a connection to us as its mailbox node. */
    public boolean serves(String client) {
        Client c = clients.get(client);
        if (!open || c == null || host.now() - c.greetedAt >= settings.clientIdleMs) {
            return false;
        }
        for (Box b : c.siblings) {
            if (b.name.equals(myName())) {
                return true; // it chose us; anyone else could greet us just to use our disk
            }
        }
        return false;
    }

    /** We are in the Internet mode, and there is a network. */
    public boolean running() {
        return running;
    }

    /** Milliseconds that only go forward, for timers. */
    public long now() {
        return host.now();
    }

    /** We greeted our mailbox nodes within this time, so the radio is awake now. */
    public boolean greetedWithin(long ms) {
        return now() - lastGreet < ms;
    }

    /** Wall clock, for anything other devices see. */
    public long wall() {
        return host.wall();
    }

    long bytesSent() {
        return links.bytesSent;
    }

    long bytesReceived() {
        return links.bytesReceived;
    }

    private boolean active() {
        return me() != null && (host.online() || forceOn);
    }

    private boolean mayServe() {
        return settings.serveOnMetered || !host.metered();
    }

    // ---- Lifecycle ----------------------------------------------------------------

    /** Called on every tick of the Net thread. */
    void tick() throws Exception {
        if (!active()) {
            if (running) {
                stop();
            }
            return;
        }
        if (!running) {
            loadOnce();
            running = true;
            lastProbe = Long.MIN_VALUE / 2;
        }
        long now = host.now();
        for (int i = 0; i < 64; i++) {
            Incoming in = queue.poll();
            if (in == null) {
                break;
            }
            handle(in.frame, in.link);
        }
        if (!promised.isEmpty()) {
            save();
            for (Runnable send : promised) {
                send.run();
            }
            promised.clear();
        }
        probe(now);
        chooseMailboxes(now);
        greet(now);
        addressServer.serve(open ? links.listenPort() : 0);
        if (now - lastLocal > settings.greetMs) {
            localMail = true; // items that came too early may be in order now
        }
        if (localMail && mine.containsKey(myName())) {
            localMail = false;
            lastLocal = now;
            deliverLocal();
        }
        deposit(now);
        if (open && store.expire(host.wall())) {
            dirty = true;
        }
        closeIdle(now);
        if (extension != null) {
            extension.tick(now);
        }
        if (dirty && now - lastSave > SAVE_MS) {
            save();
        }
    }

    /**
     * The network changed: addresses, NAT and links are all new. If we kept
     * mail for others, we hand it to their other mailbox nodes now, while we
     * are still online, since nobody can reach us here.
     */
    void networkChanged() {
        if (!running) {
            return;
        }
        boolean wasOpen = open;
        open = false;
        myAddress = null;
        probeDeadline = 0;
        links.closeAll();
        addressServer.serve(0);
        requestLinks.clear();
        for (Box box : mine.values()) {
            box.link = null;
            box.greetedAt = 0;
        }
        tried.clear();
        lastProbe = Long.MIN_VALUE / 2;
        for (Client c : clients.values()) {
            c.link = null;
        }
        if (wasOpen && active()) {
            handOff();
        }
        host.log("MAILBOX_NETWORK");
    }

    void stop() {
        links.closeAll();
        addressServer.serve(0);
        requestLinks.clear();
        for (Box box : mine.values()) {
            box.link = null;
        }
        open = false;
        running = false;
        if (dirty) {
            save();
        }
    }

    // ---- Am I open? ----------------------------------------------------------------

    /**
     * We are open if someone can connect to us without us talking to them
     * first. We listen on TCP and ask an open node we know to connect back to
     * the address our connection came from and send PROBE. Without such a
     * node, friends we talk to directly do it: they see the request in our
     * next packet (see append).
     */
    private void probe(long now) throws Exception {
        if (probeDeadline != 0 && now > probeDeadline) {
            probeDeadline = 0;
            if (!open) {
                links.stopListening();
                host.log("MAILBOX_CLOSED");
            }
        }
        if (!mayServe() || now - lastProbe < settings.probeEveryMs) {
            return;
        }
        lastProbe = now;
        int port = links.listen();
        if (port < 0) {
            return;
        }
        probeNonce = random.nextLong();
        probeDeadline = now + settings.probeWaitMs;
        long wall = host.wall();
        for (Contacts.Contact c : contacts.closest(myId(), settings.contactsLimit)) {
            if (c.lastHeard > 0 && wall - c.lastHeard < settings.aliveMs) {
                long nonce = probeNonce;
                request(c.address, packet(OverlayPacket.DIAL_ME, out -> {
                    out.writeLong(nonce);
                    out.writeShort(port);
                }));
                return;
            }
        }
    }

    // ---- Our own mailbox nodes ----------------------------------------------------

    /**
     * Keeps settings.replicas mailbox nodes: open nodes from Contacts closest
     * to our id, each through a different friend if possible, and this device
     * itself while it is open. We try one candidate at a time.
     */
    private void chooseMailboxes(long now) {
        if (open && !mine.containsKey(myName())) {
            Box self = new Box(myId(), null); // no address: it is us
            self.answeredAt = now; // nothing to wait for
            mine.put(myName(), self);
            changed();
        }
        if (!open && mine.remove(myName()) != null) {
            changed();
        }
        for (Box box : mine.values()) {
            if (box.answeredAt == 0) {
                return; // a candidate is being tried
            }
        }
        if (mine.size() >= settings.replicas) {
            return;
        }
        Set<String> usedFriends = new HashSet<>();
        for (Box box : mine.values()) {
            Contacts.Contact c = contacts.find(box.id);
            if (c != null) {
                usedFriends.add(c.via);
            }
        }
        Contacts.Contact pick = null;
        for (Contacts.Contact c : contacts.closest(myId(), settings.contactsLimit)) {
            if (mine.containsKey(c.name()) || tried.contains(c.name())) {
                continue;
            }
            if (!usedFriends.contains(c.via)) {
                pick = c;
                break;
            }
            if (pick == null) {
                pick = c;
            }
        }
        if (pick == null) {
            if (now - triedSince > settings.probeEveryMs) {
                tried.clear(); // nodes that were silent may be back
                triedSince = now;
            }
            return;
        }
        Box box = new Box(pick.id, pick.address);
        mine.put(box.name, box);
        tried.add(box.name);
        hello(box, now);
    }

    /** Keepalive to each mailbox node; one that does not answer is replaced right away. */
    private void greet(long now) throws Exception {
        for (Iterator<Box> it = mine.values().iterator(); it.hasNext(); ) {
            Box box = it.next();
            if (box.address == null) {
                continue; // this device
            }
            if (box.waiting()) {
                if (now - box.greetedAt > settings.answerMs) {
                    it.remove();
                    contacts.failed(box.id);
                    if (box.link != null) {
                        box.link.close();
                    }
                    host.log("MAILBOX_SILENT");
                    changed();
                }
                continue; // wait for the answer; greeting again would restart the clock
            }
            boolean lost = box.link == null || box.link.isClosed();
            if (lost || now - box.greetedAt > settings.greetMs) {
                hello(box, now);
            }
        }
        long wall = host.wall();
        for (Iterator<Box> it = former.values().iterator(); it.hasNext(); ) {
            Box box = it.next();
            if (wall > box.forgetAt) {
                it.remove();
                dirty = true;
            } else if (box.greetedAt == 0 || now - box.greetedAt > settings.formerGreetMs) {
                box.greetedAt = now;
                request(box.address, helloPacket());
            }
        }
    }

    private void hello(Box box, long now) {
        lastGreet = now;
        if (box.link == null || box.link.isClosed()) {
            box.link = links.open(box.address);
        }
        try {
            box.link.send(helloPacket());
            box.greetedAt = now;
        } catch (Exception e) {
            host.log("MAILBOX_ERROR " + e.getClass().getSimpleName());
        }
    }

    private byte[] helloPacket() throws Exception {
        List<Box> siblings = new ArrayList<>(mine.values());
        return packet(OverlayPacket.HELLO, out -> writeBoxes(out, siblings));
    }

    /**
     * Our mailbox changed. Friends need a new record only when fewer than 2
     * of the nodes we told them about are still ours: while one is left, a
     * sender still reaches us, and every record costs a deposit per friend.
     * The other case is the start: while we are adding nodes up to
     * `replicas`, each new one is announced.
     */
    private void changed() {
        dirty = true;
        List<Box> confirmed = new ArrayList<>();
        for (Box box : mine.values()) {
            if (box.answeredAt > 0 || box.address == null) {
                confirmed.add(box);
            }
        }
        int kept = 0;
        for (Box box : announced) {
            if (mine.containsKey(box.name)) {
                kept++;
            }
        }
        // Also while we are still filling up to `replicas` nodes: senders should know all of them.
        boolean growing = kept == announced.size() && confirmed.size() > announced.size() && announced.size() < settings.replicas;
        boolean needed = announced.isEmpty() ? !confirmed.isEmpty() : growing || kept < Math.min(2, confirmed.size());
        if (!needed) {
            return;
        }
        long forgetAt = host.wall() + settings.formerKeepMs;
        for (Box box : announced) {
            if (!mine.containsKey(box.name) && !box.name.equals(myName())) {
                box.forgetAt = forgetAt;
                box.greetedAt = 0;
                box.link = null;
                former.put(box.name, box);
            }
        }
        announced.clear();
        for (Box box : confirmed) {
            InetSocketAddress address = box.address == null ? myAddress : box.address;
            if (address != null) {
                announced.add(new Box(box.id, address));
                former.remove(box.name);
            }
        }
        announcedVersion++;
        host.log("MAILBOX_ANNOUNCE " + announced.size());
    }

    // ---- Leaving mail with friends ------------------------------------------------

    /**
     * For every friend whose mailbox we know: unacknowledged items that the
     * direct path did not deliver within settings.directFirstMs go to each of
     * its mailbox nodes, and so does our latest acknowledgement and record
     * (item 0) when the friend cannot hear them directly.
     *
     * Every item also carries our UDP addresses. In a conversation both sides
     * leave items, so both learn where to try a direct path. If our address
     * changes meanwhile, or the friend got it too long ago to try it, item 0
     * brings it again.
     */
    private void deposit(long now) throws Exception {
        long wall = host.wall();
        for (String friend : host.friends()) {
            List<Unacknowledged> waiting = host.unacknowledged(friend);
            dropAcknowledged(friend, waiting);
            List<Box> boxes = friendBoxes.get(friend);
            if (boxes == null || boxes.isEmpty()) {
                continue;
            }
            boolean direct = host.liveDirectPath(friend) != null;
            // A mailbox keeps at most storeDepositorBytes from us for this friend, so we
            // do not go further ahead than that; the rest follows as items are taken.
            int ahead = 0;
            for (Unacknowledged u : waiting) {
                if (direct && wall - u.written < settings.directFirstMs) {
                    break;
                }
                String key = friend + ":" + u.number;
                Deposit d = deposits.get(key);
                if (d == null) {
                    if (ahead + settings.storeItemBytes > settings.storeDepositorBytes) {
                        break;
                    }
                    d = new Deposit(friend, u.number, host.seal(friend, u.number));
                    deposits.put(key, d);
                    addressesGoTo(friend, now);
                }
                ahead += d.packet.length;
            }
            String state = host.acknowledgement(friend) + "/" + announcedVersion;
            if (!direct && (!state.equals(stateDeposited.get(friend)) || needsAddresses(friend, now))) {
                stateDeposited.put(friend, state);
                deposits.put(friend + ":0", new Deposit(friend, 0, host.seal(friend, 0)));
                addressesGoTo(friend, now);
            }
        }
        for (Deposit d : deposits.values()) {
            List<Box> boxes = friendBoxes.get(d.friend);
            if (boxes != null && allConfirmed(d, boxes)) {
                // A mailbox may drop an item later: it expired, or spam pushed it out. Deposit again now and then.
                if (d.redepositAt == 0) {
                    d.redepositAt = now + settings.redepositMs;
                } else if (now >= d.redepositAt) {
                    d.confirmed.clear();
                    d.redepositAt = 0;
                    d.attempts = 0;
                    d.nextTry = 0;
                }
                continue;
            }
            if (boxes == null || now < d.nextTry) {
                continue;
            }
            d.attempts++;
            d.nextTry = now + Math.min(settings.firstRetryMs << Math.min(d.attempts - 1, 20), settings.longestRetryMs);
            for (Box box : boxes) {
                if (d.confirmed.contains(box.name)) {
                    continue;
                }
                if (box.name.equals(myName())) {
                    if (open && store.keep(d.friend, myName(), d.number, d.packet, wall)) {
                        d.confirmed.add(box.name);
                        dirty = true;
                        push(d.friend);
                    }
                    continue;
                }
                request(box.address, storePacket(d.friend, d.number, d.packet));
            }
        }
    }

    /** Our items for this friend are encrypted anew, or must not go out at all. */
    void forgetDeposits(String friend) {
        deposits.values().removeIf(d -> d.friend.equals(friend));
        stateDeposited.remove(friend);
    }

    void forgetFriend(String friend) {
        forgetDeposits(friend);
        dirty |= friendBoxes.remove(friend) != null;
    }

    private void addressesGoTo(String friend, long now) {
        addressesDeposited.put(friend, host.addresses());
        addressesDepositedAt.put(friend, now);
    }

    /** Only in a conversation: otherwise each new address would cost a deposit for every friend. */
    private boolean needsAddresses(String friend, long now) {
        String addresses = host.addresses();
        if (addresses.isEmpty() || !host.talking(friend)) {
            return false;
        }
        Long at = addressesDepositedAt.get(friend);
        return !addresses.equals(addressesDeposited.get(friend)) || now - at > settings.addressFreshMs / 2;
    }

    private static boolean allConfirmed(Deposit d, List<Box> boxes) {
        for (Box box : boxes) {
            if (!d.confirmed.contains(box.name)) {
                return false;
            }
        }
        return true;
    }

    private void dropAcknowledged(String friend, List<Unacknowledged> waiting) {
        Set<Integer> numbers = new HashSet<>();
        for (Unacknowledged u : waiting) {
            numbers.add(u.number);
        }
        for (Iterator<Deposit> it = deposits.values().iterator(); it.hasNext(); ) {
            Deposit d = it.next();
            if (d.friend.equals(friend) && d.number > 0 && !numbers.contains(d.number)) {
                it.remove();
            }
        }
    }

    private byte[] storePacket(String recipient, int number, byte[] sealed) throws Exception {
        return packet(OverlayPacket.STORE, out -> {
            out.writeUTF(recipient);
            out.writeInt(number);
            out.writeShort(sealed.length);
            out.write(sealed);
        });
    }

    // ---- Frames -------------------------------------------------------------------

    private void handle(byte[] frame, TcpLinks.Link link) {
        OverlayPacket p = OverlayPacket.parse(frame);
        if (p == null || Math.abs(p.time - host.wall()) > settings.clockSkewMs) {
            return;
        }
        String from = Identity.b64(p.senderId);
        try {
            DataInputStream in = p.read();
            switch (p.type) {
                case OverlayPacket.HELLO:
                    onHello(from, in, link);
                    break;
                case OverlayPacket.STORE:
                    onStore(from, in, link);
                    break;
                case OverlayPacket.STORED:
                    onStored(from, in);
                    break;
                case OverlayPacket.MAIL:
                    onMail(from, in, link);
                    break;
                case OverlayPacket.TAKEN:
                    onTaken(from, in);
                    break;
                case OverlayPacket.DIAL_ME:
                    onDialMe(in, link);
                    break;
                case OverlayPacket.PROBE:
                    onProbe(in, link);
                    break;
                default:
                    if (extension != null && p.type >= OverlayPacket.FIRST_OF_EXTENSIONS) {
                        extension.handle(p, from, in, link::send);
                    }
                    break;
            }
        } catch (Exception e) {
            host.log("MAILBOX_BAD_FRAME");
        }
    }

    /** A recipient greets us. It signed the HELLO, so it is who it says. */
    private void onHello(String recipient, DataInputStream in, TcpLinks.Link link) throws Exception {
        if (!open) {
            return;
        }
        Client c = clients.get(recipient);
        long now = host.now();
        if (c != null && now - c.greetedAt < HELLO_GAP_MS) {
            // Too soon after the last one: a reconnect, or someone replaying or flooding. Answer that we are
            // alive, but do not send all the mail and copies again.
            c.link = link;
            link.send(packet(OverlayPacket.MAIL, out -> out.writeShort(0)));
            return;
        }
        if (c == null) {
            if (clients.size() >= settings.storeRecipients) {
                return;
            }
            c = new Client();
            clients.put(recipient, c);
        }
        c.link = link;
        c.greetedAt = now;
        c.siblings = new ArrayList<>();
        for (Box b : readBoxes(in)) {
            if (b.address.getPort() > 1023) {
                c.siblings.add(b);
            }
        }
        sendMail(recipient, link, true);
        copyToSiblings(recipient);
    }

    private void onStore(String depositor, DataInputStream in, TcpLinks.Link link) throws Exception {
        if (!open) {
            return;
        }
        String recipient = in.readUTF();
        int number = in.readInt();
        byte[] sealed = new byte[in.readUnsignedShort()];
        in.readFully(sealed);
        if (!store.keep(recipient, depositor, number, sealed, host.wall())) {
            return;
        }
        dirty = true;
        // STORED is a promise, so it goes out only after the store is on disk: once per tick, see tick().
        byte[] digest = MailStore.digestOf(sealed);
        byte[] stored = packet(OverlayPacket.STORED, out -> {
            out.writeUTF(recipient);
            out.writeInt(number);
            out.write(digest);
        });
        promised.add(() -> link.send(stored));
        if (recipient.equals(myName())) {
            localMail = true;
        } else {
            push(recipient);
            copyToSiblings(recipient);
        }
    }

    private void onStored(String box, DataInputStream in) throws Exception {
        String recipient = in.readUTF();
        int number = in.readInt();
        Deposit d = deposits.get(recipient + ":" + number);
        if (d != null && d.confirmed.add(box) && number > 0) {
            host.log("MAILBOX_STORED " + host.label(recipient) + " #" + number + " " + d.confirmed.size());
        }
        heardFromContact(box);
    }

    /** Mail from one of our mailbox nodes; an empty MAIL answers a greeting. Nobody else may send us MAIL. */
    private void onMail(String boxName, DataInputStream in, TcpLinks.Link link) throws Exception {
        Box box = mine.get(boxName);
        if (box == null) {
            box = former.get(boxName);
        }
        if (box == null) {
            return;
        }
        boolean first = box.answeredAt == 0;
        box.answeredAt = host.now();
        if (first && mine.containsKey(boxName)) {
            changed(); // a new mailbox node is confirmed
        }
        heardFromContact(boxName);
        int n = in.readUnsignedShort();
        List<byte[]> packets = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            byte[] packet = new byte[in.readUnsignedShort()];
            in.readFully(packet);
            packets.add(packet);
        }
        List<byte[]> left = withHeld(packets);
        List<byte[]> taken = accept(left);
        keepHeld(left);
        if (!taken.isEmpty()) {
            link.send(packet(OverlayPacket.TAKEN, out -> {
                out.writeShort(taken.size());
                for (byte[] d : taken) {
                    out.write(d);
                }
            }));
        }
    }

    /** Signed by the recipient, so only it can make us forget its mail. */
    private void onTaken(String recipient, DataInputStream in) throws Exception {
        int n = in.readUnsignedShort();
        List<byte[]> digests = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            byte[] d = new byte[8];
            in.readFully(d);
            digests.add(d);
        }
        if (store.taken(recipient, digests)) {
            dirty = true;
        }
    }

    /**
     * Someone asks us to check whether it is open. We connect only to the IP
     * its connection came from, so this cannot aim us at anyone else.
     */
    private void onDialMe(DataInputStream in, TcpLinks.Link link) throws Exception {
        long nonce = in.readLong();
        int port = in.readUnsignedShort();
        dial(link.remote.getAddress().getHostAddress(), new InetSocketAddress(link.remote.getAddress(), port), nonce);
    }

    private void dial(String key, InetSocketAddress to, long nonce) throws Exception {
        long now = host.now();
        Long last = dialed.get(key);
        if (to.getPort() <= 1023 || (last != null && now - last < DIAL_INTERVAL_MS)) {
            return;
        }
        if (dialed.size() > 1000) {
            dialed.clear();
        }
        dialed.put(key, now);
        links.open(to).send(packet(OverlayPacket.PROBE, out -> {
            out.writeLong(nonce);
            Contacts.writeAddress(out, to);
        }));
    }

    private void onProbe(DataInputStream in, TcpLinks.Link link) throws Exception {
        long nonce = in.readLong();
        InetSocketAddress dialedAddress = Contacts.readAddress(in);
        link.close();
        if (probeDeadline == 0 || nonce != probeNonce || !link.inbound) {
            return;
        }
        if (!UdpAddress.isPublic(dialedAddress.getAddress()) && !forceOn) {
            return; // a friend in our own local network reached us; that does not mean others can
        }
        probeDeadline = 0;
        if (!open || !dialedAddress.equals(myAddress)) {
            open = true;
            myAddress = dialedAddress;
            sampleAt = Long.MIN_VALUE / 2;
            host.log("MAILBOX_OPEN");
        }
    }

    // ---- Delivering mail to the app -------------------------------------------------

    /**
     * Hands mailbox packets to the app. The app may take items only in order,
     * so we go round until nothing new is taken. What was taken is removed
     * from `left`; returns the digests of packets the mailbox may forget.
     */
    private List<byte[]> accept(List<byte[]> left) throws Exception {
        List<byte[]> done = new ArrayList<>();
        boolean progress = true;
        while (progress && !left.isEmpty()) {
            progress = false;
            for (Iterator<byte[]> it = left.iterator(); it.hasNext(); ) {
                byte[] packet = it.next();
                if (host.takeFromMailbox(packet)) {
                    done.add(MailStore.digestOf(packet));
                    it.remove();
                    progress = true;
                }
            }
        }
        return done;
    }

    /**
     * New items plus the held ones, each once. accept() takes what it can in any order; what it
     * leaves becomes the new held list. The oldest are dropped past MAX_HELD: a mailbox still has
     * them and sends them again at the next greeting.
     */
    private List<byte[]> withHeld(List<byte[]> packets) throws Exception {
        Map<String, byte[]> all = new LinkedHashMap<>();
        for (byte[] p : held) {
            all.put(Identity.b64(MailStore.digestOf(p)), p);
        }
        for (byte[] p : packets) {
            all.put(Identity.b64(MailStore.digestOf(p)), p);
        }
        return new ArrayList<>(all.values());
    }

    private void keepHeld(List<byte[]> left) {
        held.clear();
        held.addAll(left.subList(Math.max(0, left.size() - MAX_HELD), left.size()));
    }

    /** This device is one of its own mailbox nodes. */
    private void deliverLocal() throws Exception {
        List<MailStore.Item> items = store.waitingFor(myName());
        if (items.isEmpty()) {
            return;
        }
        List<byte[]> packets = new ArrayList<>();
        for (MailStore.Item item : items) {
            packets.add(item.packet);
        }
        if (store.taken(myName(), accept(packets))) {
            dirty = true;
        }
    }

    private void push(String recipient) throws Exception {
        Client c = clients.get(recipient);
        if (c != null && c.link != null && !c.link.isClosed() && host.now() - c.greetedAt < settings.clientIdleMs) {
            sendMail(recipient, c.link, false);
        }
    }

    /** Sends a recipient its waiting mail, one item per frame, or an empty MAIL to answer a greeting. */
    private void sendMail(String recipient, TcpLinks.Link link, boolean answer) throws Exception {
        List<MailStore.Item> items = new ArrayList<>(store.waitingFor(recipient));
        if (items.isEmpty() && answer) {
            link.send(packet(OverlayPacket.MAIL, out -> out.writeShort(0)));
        }
        for (MailStore.Item item : items) {
            link.send(packet(OverlayPacket.MAIL, out -> {
                out.writeShort(1);
                out.writeShort(item.packet.length);
                out.write(item.packet);
            }));
        }
    }

    /**
     * A recipient told us its other mailbox nodes. Each one should hold every
     * item: a sender may have reached only some of them, and the recipient may
     * have replaced one. Every item goes to every sibling once.
     */
    private void copyToSiblings(String recipient) throws Exception {
        Client c = clients.get(recipient);
        if (c == null) {
            return;
        }
        for (MailStore.Item item : store.waitingFor(recipient)) {
            for (Box sibling : c.siblings) {
                // At most MAX_BOXES copies of an item ever: otherwise fake siblings in HELLO would make us send it anywhere.
                if (sibling.name.equals(myName()) || sibling.address == null || item.copiedTo.size() >= MAX_BOXES
                        || !item.copiedTo.add(sibling.name)) {
                    continue;
                }
                request(sibling.address, storePacket(recipient, item.number, item.packet));
            }
        }
    }

    /** We stopped being open while online: give everything we keep to the recipients' other mailbox nodes. */
    private void handOff() {
        try {
            for (String recipient : new ArrayList<>(store.byRecipient.keySet())) {
                for (MailStore.Item item : store.waitingFor(recipient)) {
                    item.copiedTo.clear();
                }
                copyToSiblings(recipient);
            }
            host.log("MAILBOX_HANDOFF " + store.size());
        } catch (Exception e) {
            host.log("MAILBOX_ERROR " + e.getClass().getSimpleName());
        }
    }

    // ---- What friends tell each other ---------------------------------------------

    /**
     * Written into every packet to a friend, after the address candidate:
     * our mailbox nodes, a few open nodes we know, ourselves if open, and a
     * request to check whether we are open.
     */
    void append(DataOutputStream out, String friend) throws IOException {
        if (me() == null) {
            return;
        }
        long now = host.now();
        if (contacts != null && now - sampleAt > settings.sampleEveryMs) {
            sampleAt = now;
            sample = contacts.sample(settings.sampleSize, host.wall(), settings.aliveMs, random);
        }
        out.writeByte(BLOCK);
        out.writeByte(BLOCK_VERSION);
        boolean asking = probeDeadline != 0 && links.listening();
        out.writeShort(asking ? links.listenPort() : 0);
        if (asking) {
            out.writeLong(probeNonce);
        }
        writeBoxes(out, announced);
        List<Box> known = new ArrayList<>();
        for (Contacts.Contact c : sample) {
            if (!c.via.equals(friend)) {
                known.add(new Box(c.id, c.address));
            }
        }
        if (open && myAddress != null) {
            known.add(new Box(myId(), myAddress));
        }
        writeBoxes(out, known);
    }

    /**
     * The user added a friend by a link with its mailbox nodes. We cannot tell
     * whether the link is newer than what we know, so we use both until the
     * friend itself sends its record.
     */
    void learnFromLink(String friend, List<Box> nodes) {
        if (nodes.isEmpty()) {
            return;
        }
        loadOnce(); // also in local mode: the user may turn the Internet mode on later
        Map<String, Box> all = new LinkedHashMap<>();
        for (Box b : nodes) {
            all.put(b.name, b);
            contacts.addFromFriend(b.id, b.address, friend, host.wall());
        }
        for (Box b : friendBoxes.getOrDefault(friend, new ArrayList<>())) {
            if (all.size() < MAX_BOXES) {
                all.putIfAbsent(b.name, b);
            }
        }
        useBoxes(friend, new ArrayList<>(all.values()));
        save();
    }

    private void useBoxes(String friend, List<Box> boxes) {
        friendBoxes.put(friend, boxes);
        for (Deposit d : deposits.values()) {
            if (d.friend.equals(friend)) {
                d.nextTry = 0; // try the new mailbox at once
                d.attempts = 0;
            }
        }
        host.log("MAILBOX_FRIEND " + host.label(friend) + " " + boxes.size());
    }

    /** Reads what append wrote, if it is there; leaves the stream untouched otherwise. */
    void learn(DataInputStream in, Identity from, boolean cameDirectly, boolean isFriend) throws Exception {
        in.mark(2);
        if (in.read() != BLOCK) {
            in.reset();
            return;
        }
        if (in.readUnsignedByte() != BLOCK_VERSION) {
            return; // a newer version; the rest of the packet is lost to us
        }
        int probePort = in.readUnsignedShort();
        long nonce = probePort > 0 ? in.readLong() : 0;
        List<Box> boxes = readBoxes(in);
        List<Box> known = readBoxes(in);
        if (contacts == null) {
            return;
        }
        if (!isFriend) { // we take nothing from a stranger but where to answer, and do not connect to it
            if (!boxes.isEmpty()) {
                friendBoxes.put(from.id, boxes);
                dirty = true;
            }
            return;
        }
        InetSocketAddress direct = host.liveDirectPath(from.id);
        if (probePort > 0 && cameDirectly && direct != null) {
            dial("friend:" + from.id, new InetSocketAddress(direct.getAddress(), probePort), nonce);
        }
        long wall = host.wall();
        for (Box b : boxes) {
            contacts.addFromFriend(b.id, b.address, from.id, wall);
        }
        for (Box b : known) {
            contacts.addFromFriend(b.id, b.address, from.id, wall);
        }
        if (!boxes.isEmpty() && !sameBoxes(boxes, friendBoxes.get(from.id))) {
            useBoxes(from.id, boxes);
        }
        dirty = true;
    }

    private static boolean sameBoxes(List<Box> a, List<Box> b) {
        if (b == null || a.size() != b.size()) {
            return false;
        }
        for (int i = 0; i < a.size(); i++) {
            if (!a.get(i).name.equals(b.get(i).name) || !a.get(i).address.equals(b.get(i).address)) {
                return false;
            }
        }
        return true;
    }

    // ---- Helpers ------------------------------------------------------------------

    private byte[] packet(int type, OverlayPacket.Body body) throws Exception {
        return OverlayPacket.make(me(), type, host.wall(), body);
    }

    /** Sends a one-off request to an open node, reusing a recent connection to it. */
    public void request(InetSocketAddress to, byte[] frame) {
        String key = to.toString();
        TcpLinks.Link link = requestLinks.get(key);
        if (link == null || link.isClosed()) {
            link = links.open(to);
            requestLinks.put(key, link);
        }
        link.send(frame);
    }

    private void heardFromContact(String name) {
        Contacts.Contact c = contacts.find(Identity.decode(name));
        if (c != null) {
            contacts.heard(c.id, c.address, host.wall());
            dirty = true;
        }
    }

    private void closeIdle(long now) {
        Set<TcpLinks.Link> keep = new HashSet<>();
        for (Box box : mine.values()) {
            if (box.link != null) {
                keep.add(box.link);
            }
        }
        for (Iterator<Map.Entry<String, Client>> it = clients.entrySet().iterator(); it.hasNext(); ) {
            Map.Entry<String, Client> e = it.next();
            Client c = e.getValue();
            if (c.link != null && now - c.greetedAt < settings.clientIdleMs) {
                keep.add(c.link);
            } else if (store.waitingFor(e.getKey()).isEmpty() && now - c.greetedAt > settings.formerKeepMs) {
                it.remove(); // nothing waiting, not seen for a day
            }
        }
        links.closeIdle(settings.idleLinkMs, keep);
        requestLinks.values().removeIf(TcpLinks.Link::isClosed);
    }

    public static void writeBoxes(DataOutputStream out, List<Box> boxes) throws IOException {
        List<Box> withAddress = new ArrayList<>();
        for (Box b : boxes) {
            if (b.address != null && withAddress.size() < MAX_BOXES) {
                withAddress.add(b);
            }
        }
        out.writeByte(withAddress.size());
        for (Box b : withAddress) {
            out.write(b.id);
            Contacts.writeAddress(out, b.address);
        }
    }

    public static List<Box> readBoxes(DataInputStream in) throws IOException {
        int n = in.readUnsignedByte();
        if (n > MAX_BOXES) {
            throw new IOException("Too many boxes");
        }
        List<Box> boxes = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            boxes.add(new Box(Contacts.readId(in), Contacts.readAddress(in)));
        }
        return boxes;
    }

    // ---- On disk ------------------------------------------------------------------

    private void loadOnce() {
        if (!loaded) {
            load();
            loaded = true;
        }
    }

    private void load() {
        contacts = new Contacts(myId(), settings);
        if (!files.has(FILE)) {
            return;
        }
        try (DataInputStream in = files.read(FILE)) {
            contacts.load(in);
            announcedVersion = in.readInt();
            announced.addAll(readBoxes(in));
            int formerCount = in.readUnsignedByte();
            for (int i = 0; i < formerCount; i++) {
                Box b = new Box(Contacts.readId(in), Contacts.readAddress(in));
                b.forgetAt = in.readLong();
                former.put(b.name, b);
            }
            int friendCount = in.readUnsignedShort();
            for (int i = 0; i < friendCount; i++) {
                String friend = in.readUTF();
                List<Box> boxes = readBoxes(in);
                if (host.knows(friend)) {
                    friendBoxes.put(friend, boxes);
                }
            }
            store.load(in);
            if (in.read() != -1) {
                throw new IOException("Unexpected data");
            }
            // Greet the nodes friends know about first: they are the ones senders use.
            for (Box b : announced) {
                if (!b.name.equals(myName())) {
                    mine.put(b.name, new Box(b.id, b.address));
                }
            }
            localMail = true;
        } catch (Exception e) {
            // Start clean rather than with half a state, and keep the file for a look: the next save would overwrite it.
            host.log("MAILBOX_LOAD_ERROR");
            contacts = new Contacts(myId(), settings);
            announced.clear();
            former.clear();
            friendBoxes.clear();
            mine.clear();
            store.byRecipient.clear();
            files.file(FILE).renameTo(files.file(FILE + ".bad"));
        }
    }

    private void save() {
        try {
            files.write(FILE, out -> {
                contacts.save(out);
                out.writeInt(announcedVersion);
                writeBoxes(out, announced);
                List<Box> formerBoxes = new ArrayList<>(former.values());
                formerBoxes = formerBoxes.subList(0, Math.min(formerBoxes.size(), MAX_BOXES));
                out.writeByte(formerBoxes.size());
                for (Box b : formerBoxes) {
                    out.write(b.id);
                    Contacts.writeAddress(out, b.address);
                    out.writeLong(b.forgetAt);
                }
                out.writeShort(friendBoxes.size());
                for (Map.Entry<String, List<Box>> e : friendBoxes.entrySet()) {
                    out.writeUTF(e.getKey());
                    writeBoxes(out, e.getValue());
                }
                store.save(out);
            });
            dirty = false;
            lastSave = host.now();
        } catch (IOException e) {
            host.log("MAILBOX_WRITE_ERROR");
        }
    }

    /** One line for logs and checks. Counts only, no ids or addresses. */
    String describe() {
        return "open=" + open + " mine=" + mine.size() + " announced=" + announced.size() + " friendsWithBoxes="
                + friendBoxes.size() + " contacts=" + (contacts == null ? 0 : contacts.all().size()) + " stored="
                + store.size() + " deposits=" + deposits.size();
    }
}
