package mesh.core;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.File;
import java.io.IOException;
import java.net.InetSocketAddress;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.security.KeyFactory;
import java.security.MessageDigest;
import java.security.PrivateKey;
import java.security.spec.PKCS8EncodedKeySpec;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.function.Consumer;
import java.util.function.Function;

/**
 * This device in the Mesh network. A Node delivers numbered items, plain bytes
 * to it, to other devices (peers): encrypted, in order, each once, also when
 * the two are never online together. What the bytes mean is the app's
 * business; core/README.md shows where the border is.
 *
 * Between two peers there are two streams of items, one each way. A packet
 * carries who we are, the last item we received in order (the
 * acknowledgement), at most one item, and our outside UDP addresses. After that
 * come optional blocks: our mailbox record ('M'), relay grants.
 *
 * There are two layers of encryption. The outer one (Identity.seal) covers the
 * whole packet. The item inside is encrypted once more with keys that change
 * all the time (Ratchet), so an old item cannot be read even by someone who
 * steals our keys later. SECURITY.md explains both.
 *
 * One lock guards everything: the App object. The network thread takes it
 * before it calls us, and the app must hold it when it does.
 */
public final class Node {
    static final int MAX_PACKET = 4096;
    private static final int HAS_INVITE = 1, HAS_START_KEY = 2, HAS_UNREAD = 4; // what follows in a packet
    private static final int MAX_ADDRESSES = 512; // characters
    private static final int PAIR_TAG = 8; // bytes
    private static final int LOG_LENGTH = 90_000, LOG_CUT = 18_000; // characters; when it is full, so much goes
    private static final String LOG_FILE = "events.log";
    private static final String PEER_SUFFIX = ".peer";
    static final String PROFILE_FILE = "profile";

    /**
     * The app on top of a node. It keeps the items of both streams, and the
     * node keeps none: otherwise every message would be on the disk twice. The
     * numbers of items start at 1 and have no gaps.
     *
     * A whole packet is at most 4096 bytes, and mailbox nodes take up to 3500.
     * With what the packet carries besides, an item should not exceed 2 KB.
     */
    public interface App {
        /** How many items we have written to this peer so far. To send one, the app only adds it. */
        int written(Peer to);

        /** An item we have written. It may be asked for again until the peer acknowledges it. */
        byte[] item(Peer to, int number) throws IOException;

        long writtenAt(Peer to, int number);

        /** How many items of this peer the app has. Asked once, at the start. */
        int received(Peer from);

        /**
         * The next item from a peer. When this returns true, the item must be
         * on the disk: we acknowledge it, and the peer never sends it again.
         * False or an exception: not now, it comes again later.
         */
        boolean receive(Peer from, int number, long time, byte[] item, String route) throws Exception;

        /** The peer has the items after `before` up to by.acknowledged(). */
        void acknowledged(Peer by, int before);

        /**
         * Someone came with a link of ours. If it was a personal invitation,
         * the user has agreed already, and the peer may be one we know.
         * Otherwise the peer is new and SILENT until the app calls open().
         */
        void came(Peer peer, boolean invited) throws Exception;

        /** A stranger had to make room for newer ones, or all were turned away. As if they had never come. */
        void forgotten(Peer peer) throws IOException;
    }

    /** What we let a peer do. */
    public enum Access {
        OPEN,
        SILENT, // a stranger with our public link: we take their items, but nothing tells them that we are here
        BLOCKED
    }

    /** How we can reach a peer right now. */
    public enum Route { NO_NETWORK, SEARCHING, SEARCHING_LOCALLY, MAILBOX, DIRECT }

    /** Another device. */
    public static final class Peer {
        public final Identity who;
        final int number; // for the log
        final long since; // when they appeared here
        Access access;
        byte[] invite; // the code from their link; we show it until they acknowledge an item. Null if we met in another way
        Ratchet ratchet;
        int received, ack;
        Route route = Route.SEARCHING;
        long restartedAt = Long.MIN_VALUE / 2;
        boolean keysRefused;

        private Peer(int number, Identity who, long since, Access access, Ratchet ratchet) {
            this.number = number;
            this.who = who;
            this.since = since;
            this.access = access;
            this.ratchet = ratchet;
        }

        /** A short name for the log, without the id. */
        public String label() {
            return "p" + number;
        }

        public Access access() {
            return access;
        }

        public Route route() {
            return route;
        }

        /** The peer has our items up to this one. */
        public int acknowledged() {
            return ack;
        }

        /** The peer has proved that it owns its keys, so there is a safety number. */
        public boolean confirmed() {
            return ratchet.confirmed;
        }

        /** We have come with a link of theirs and heard nothing yet. */
        public boolean unanswered() {
            return invite != null && !ratchet.confirmed;
        }
    }

    public final ProfileFiles files;
    public final Mailboxes mailboxes;
    final Settings settings;
    final App app;
    final Object lock;
    final Map<String, Peer> peers = new LinkedHashMap<>();
    final Net net; // null if packets are carried by hand: packet() and accept()
    PeerRelay relay;
    Identity me;
    private final Outbox outbox;
    private final Invites invites;
    private final Consumer<String> diagnostics;
    private final StringBuilder trace = new StringBuilder();
    private OwnKeys keys;
    private byte[] publicCode; // the code in our public link
    private int numbers; // how many peers have got a number
    private long keysRenewed; // wall clock
    boolean web;
    String type = "OTHER";
    private Object networkIdentity;

    /**
     * Opens the profile in this directory or prepares a new one, see setup().
     * Nothing moves until start().
     *
     * @param transport makes the network, or null for none
     * @param diagnostics gets every line of the log, for a field test; or null
     */
    public Node(File dir, App app, Settings settings, Function<Node, Net> transport, Vault.KeyProtector protector,
            Consumer<String> diagnostics) throws Exception {
        this.app = app;
        this.lock = app;
        this.settings = settings;
        this.diagnostics = diagnostics;
        files = new ProfileFiles(dir, protector);
        outbox = new Outbox(dir);
        readLog();
        mailboxes = new Mailboxes(new MailboxHost(), settings, files);
        invites = new Invites(this);
        if (files.file(PROFILE_FILE).exists()) {
            loadProfile();
            for (String name : files.names("", PEER_SUFFIX)) {
                try {
                    Peer p = loadPeer(name);
                    peers.put(p.who.id, p);
                } catch (Exception e) {
                    files.markUnreadable(name);
                }
            }
            invites.load();
        }
        net = transport == null ? null : transport.apply(this);
    }

    /** After the app has loaded what it knows about the peers. Without `threaded`, a simulator drives Net.pump(). */
    public void start(boolean threaded) {
        for (Peer p : new ArrayList<>(peers.values())) {
            p.received = app.received(p);
            if (p.ack > app.written(p)) {
                leaveAlone(p); // the app has lost items the peer already has
                log("HISTORY_MISSING " + p.label());
            }
        }
        for (Peer p : peers.values()) {
            logPair(p);
        }
        if (net != null && threaded) {
            net.start();
        }
    }

    public void close() {
        synchronized (lock) {
            if (net != null) {
                net.shutdown();
            }
            log("STOP");
        }
    }

    // ---- Files --------------------------------------------------------------------------

    private void loadProfile() throws Exception {
        try (DataInputStream d = files.read(PROFILE_FILE)) {
            String card = d.readUTF();
            PrivateKey secret = KeyFactory.getInstance("EC").generatePrivate(new PKCS8EncodedKeySpec(Identity.decode(d.readUTF())));
            me = Identity.fromCard(card, secret);
            web = d.readBoolean();
            publicCode = Identity.decode(d.readUTF());
            keys = OwnKeys.load(d.readUTF());
            keysRenewed = d.readLong();
        }
    }

    private void saveProfile() throws IOException {
        files.write(PROFILE_FILE, d -> {
            d.writeUTF(me.card());
            d.writeUTF(Identity.b64(me.secret.getEncoded()));
            d.writeBoolean(web);
            d.writeUTF(Identity.b64(publicCode));
            d.writeUTF(keys.save());
            d.writeLong(keysRenewed);
        });
    }

    /**
     * Saves a peer with these keys and only then uses them: an item must not
     * leave us, or be shown, with keys that a crash would bring back.
     */
    private void save(Peer p, Ratchet next) throws IOException {
        files.write(p.who.id + PEER_SUFFIX, d -> {
            d.writeUTF(p.who.card());
            d.writeLong(p.since);
            d.writeByte(p.access.ordinal());
            d.writeInt(p.ack);
            d.writeByte(p.invite == null ? 0 : p.invite.length);
            if (p.invite != null) {
                d.write(p.invite);
            }
            next.save(d);
        });
        boolean firstProof = next.confirmed && !p.ratchet.confirmed;
        p.ratchet = next;
        if (firstProof) {
            logPair(p);
        }
    }

    private Peer loadPeer(String name) throws Exception {
        try (DataInputStream d = files.read(name)) {
            Identity who = Identity.fromCard(d.readUTF());
            Peer p = new Peer(++numbers, who, d.readLong(), Access.values()[d.readUnsignedByte()], new Ratchet(me.id, who.id));
            p.ack = d.readInt();
            byte[] code = new byte[d.readUnsignedByte()];
            d.readFully(code);
            p.invite = code.length == 0 ? null : code;
            p.ratchet.load(d);
            if (p.ack < 0 || !name.equals(who.id + PEER_SUFFIX) || d.read() != -1) {
                throw new IOException("Damaged peer file");
            }
            outbox.drop(who.id, p.ack);
            return p;
        }
    }

    /**
     * For a peer whose items the app cannot read. Its files stay as they are,
     * and nothing is taken from it: new items wait on its side.
     */
    public void leaveAlone(Peer p) {
        files.markUnreadable(p.who.id + PEER_SUFFIX);
        peers.remove(p.who.id);
    }

    // ---- Profile --------------------------------------------------------------------------

    /** Null until setup(). */
    public Identity me() {
        return me;
    }

    public void setup(String name, boolean internet) throws Exception {
        if (me != null) {
            throw new IOException("There is a profile already");
        }
        Identity made = Identity.make(name);
        keys = OwnKeys.make();
        keysRenewed = timestamp();
        publicCode = Identity.random(ContactLink.INVITE);
        me = made;
        web = internet;
        try {
            saveProfile();
        } catch (IOException e) {
            me = null;
            throw e;
        }
        internetChanged();
    }

    private void internetChanged() {
        log("INTERNET=" + web);
        if (net != null) {
            net.reset();
        }
    }

    public boolean internet() {
        return web;
    }

    /** Whether we may use the Internet, not only the local network. */
    public void internet(boolean enabled) {
        if (me == null || web == enabled) {
            return;
        }
        web = enabled;
        try {
            saveProfile();
            internetChanged();
        } catch (IOException e) {
            web = !enabled;
            log("PROFILE_WRITE_ERROR");
        }
    }

    /** OFFLINE, WIFI, CELL, or any other word. CELL costs the user money, so there we do not keep mail for others. */
    public String network() {
        return type;
    }

    /** The app tells what network we are in now. Another `identity` means another network of the same type. */
    public void network(String value, Object identity) {
        if (!type.equals(value) || !Objects.equals(networkIdentity, identity)) {
            type = value;
            networkIdentity = identity;
            log("NETWORK " + value);
            if (net != null) {
                net.reset();
            }
        }
    }

    /** Called often by the Net thread. New start keys, see OwnKeys. */
    void renewKeys() throws IOException {
        if (me != null && timestamp() - keysRenewed >= settings.startKeyMs) {
            keys.renew();
            keysRenewed = timestamp();
            saveProfile();
            log("START_KEY_RENEWED");
        }
    }

    // ---- Links ------------------------------------------------------------------------------

    /** A link for one person, who comes in at once. With our mailbox nodes if we have them. */
    public String invitation() throws IOException {
        return ContactLink.write(me, invites.create(), keys, mailboxes.announcedNodes());
    }

    /** The public link: whoever has it can ask to come in. It does not name our own address if it can do without. */
    public String link() {
        List<Mailboxes.Box> others = mailboxes.announcedNodes();
        others.removeIf(node -> node.name.equals(me.id));
        return ContactLink.write(me, publicCode, keys, others.isEmpty() ? mailboxes.announcedNodes() : others);
    }

    /** Whoever has the old public link and is not a peer yet cannot write to us any more. */
    public void replaceLink() throws IOException {
        byte[] old = publicCode;
        publicCode = Identity.random(ContactLink.INVITE);
        keys.renewAndForget();
        keysRenewed = timestamp();
        try {
            saveProfile();
        } catch (IOException e) {
            publicCode = old;
            throw e;
        }
        log("LINK_REPLACED");
    }

    /** Every code someone can come with: from the public link and from the personal invitations. */
    List<byte[]> codes() {
        List<byte[]> out = invites.codes();
        out.add(publicCode);
        return out;
    }

    // ---- Peers --------------------------------------------------------------------------------

    public List<Peer> peers() {
        return new ArrayList<>(peers.values());
    }

    /** Null if we do not know them. */
    public Peer peer(String id) {
        return peers.get(id);
    }

    /** A link the user got from a friend. Throws LinkException. */
    public Peer add(String text) throws Exception {
        ContactLink link = ContactLink.parse(text, me);
        Peer p = meet(link.who);
        if (p.access == Access.BLOCKED) {
            throw new LinkException(LinkException.Reason.BLOCKED);
        }
        p.invite = link.invite; // also if we have met in another way: with it they let us in at once
        Ratchet next = p.ratchet.copy();
        boolean startOver = !p.ratchet.ready && next.learn(link.sessionIdentity, link.startKey) == Ratchet.Learned.NEW_IDENTITY
                && p.ratchet.peerIdentity != null; // otherwise nothing is encrypted yet
        save(p, next);
        if (startOver) {
            encryptAgain(p);
        }
        mailboxes.learnFromLink(p.who.id, link.nodes);
        return p;
    }

    /**
     * The peer with this identity, whom the user or a friend of ours has
     * chosen: a new one is OPEN, and a silent one becomes OPEN.
     */
    public Peer meet(Identity who) throws Exception {
        if (me.id.equals(who.id)) {
            throw new LinkException(LinkException.Reason.OUR_OWN);
        }
        Peer p = peers.get(who.id);
        if (p == null) {
            return make(who, Access.OPEN);
        }
        open(p);
        return p;
    }

    private Peer make(Identity who, Access access) throws IOException {
        Peer p = new Peer(numbers + 1, who, timestamp(), access, new Ratchet(me.id, who.id));
        save(p, p.ratchet); // throws if there is a file we cannot read
        numbers++;
        peers.put(who.id, p);
        return p;
    }

    /** From now on we answer this stranger. A blocked peer stays blocked. */
    public void open(Peer p) throws IOException {
        if (p.access == Access.SILENT) {
            access(p, Access.OPEN);
        }
    }

    /** Nothing is taken from this peer, and nothing is sent to it. */
    public void block(Peer p) throws IOException {
        access(p, Access.BLOCKED);
        mailboxes.forgetDeposits(p.who.id);
    }

    public void unblock(Peer p) throws IOException {
        access(p, Access.OPEN);
    }

    private void access(Peer p, Access access) throws IOException {
        Access old = p.access;
        p.access = access;
        try {
            save(p, p.ratchet);
        } catch (IOException e) {
            p.access = old;
            throw e;
        }
    }

    /** Whether we may show this peer that we are here: acknowledge, say hello, tell our address. */
    static boolean answers(Peer p) {
        return p != null && p.access == Access.OPEN;
    }

    /** Every peer the network talks to. */
    String[] ids() {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (answers(p)) {
                out.add(p.who.id);
            }
        }
        return out.toArray(new String[0]);
    }

    /** Those who came with the public link and wait for an answer, the oldest first. */
    public List<Peer> strangers() {
        List<Peer> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.access == Access.SILENT) {
                out.add(p);
            }
        }
        out.sort(Comparator.comparingLong(p -> p.since));
        return out;
    }

    /**
     * If too many strangers wait, the oldest one goes. Its app does not know:
     * it goes on trying, so an honest person comes back later. If we refused
     * new ones instead, a flood would keep everybody out for good.
     */
    private void makeRoomForStranger() throws IOException {
        List<Peer> waiting = strangers();
        for (int i = 0; i <= waiting.size() - settings.requestsMax; i++) {
            forget(waiting.get(i));
            log("REQUEST_DROPPED");
        }
    }

    /** The public link has leaked: turns away everyone who waits for an answer, and makes the link useless. */
    public void rejectStrangersAndReplaceLink() throws IOException {
        replaceLink();
        for (Peer p : strangers()) {
            forget(p);
        }
        log("REQUESTS_REJECTED");
    }

    private void forget(Peer p) throws IOException {
        String id = p.who.id;
        files.delete(id + PEER_SUFFIX); // first: without it the rest is not loaded
        peers.remove(id);
        outbox.clear(id);
        mailboxes.forgetFriend(id);
        if (net != null) {
            net.forget(id);
        }
        app.forgotten(p);
    }

    /** See SafetyNumber. Null until the peer has proved that it owns its keys. */
    public String safetyNumber(Peer p) throws Exception {
        return p.ratchet.confirmed ? SafetyNumber.of(me, keys.identity(), p.who, p.ratchet.peerIdentity) : null;
    }

    /** An item for this peer has no acknowledgement yet. */
    boolean waiting(Peer p) {
        return p.ack < app.written(p);
    }

    // ---- Building packets --------------------------------------------------------------------

    /** A packet for a peer, with the next item or without. For tests and for transports of the app's own. */
    public byte[] packet(String id, boolean include) throws Exception {
        return packet(id, include, true);
    }

    byte[] packet(String id, boolean include, boolean announce) throws Exception {
        Peer p = peers.get(id);
        return build(p, include && waiting(p) ? p.ack + 1 : 0, announce, net == null || !announce ? "" : net.addressesToTell());
    }

    /** A packet to leave on a mailbox node of a friend: item seq, or none if 0. */
    byte[] packetFor(String id, int seq) throws Exception {
        return build(peers.get(id), seq, true, net == null ? "" : net.addressesToTell());
    }

    private byte[] build(Peer p, int seq, boolean announce, String addresses) throws Exception {
        byte[] item = seq > 0 ? sealedItem(p, seq) : null; // null too while we do not know the peer's keys
        byte[] code = p.invite;
        boolean startKey = !p.ratchet.ready || p.ratchet.unread != null;
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        DataOutputStream d = new DataOutputStream(buf);
        d.writeUTF(me.card());
        d.writeByte((code == null ? 0 : HAS_INVITE) | (startKey ? HAS_START_KEY : 0) | (p.ratchet.unread == null ? 0 : HAS_UNREAD));
        if (code != null) {
            d.write(code);
        }
        if (startKey) {
            d.write(keys.identity());
            d.write(keys.startKey());
        }
        if (p.ratchet.unread != null) {
            d.write(p.ratchet.unread);
        }
        d.writeInt(p.received);
        d.writeInt(item == null ? 0 : seq);
        if (item != null) {
            d.writeShort(item.length);
            d.write(item);
        }
        d.writeUTF(addresses);
        if (announce) {
            mailboxes.append(d, p.who.id);
        }
        if (relay != null && announce) {
            relay.append(d, p.who.id);
        }
        byte[] sealed = me.seal(p.who, buf.toByteArray());
        if (sealed.length > MAX_PACKET && announce) {
            return build(p, seq, false, addresses); // the item matters more than the hints
        }
        return sealed;
    }

    /** False while we wait for the peer's keys: then we can only say hello. */
    boolean canSeal(String id) {
        return peers.get(id).ratchet.canEncrypt();
    }

    /** Our item, encrypted for the peer; always the same bytes for the same item, see Outbox. */
    private byte[] sealedItem(Peer p, int seq) throws Exception {
        byte[] item = outbox.get(p.who.id, seq);
        if (item != null || !p.ratchet.canEncrypt()) {
            return item;
        }
        Ratchet next = p.ratchet.copy();
        Map<Integer, byte[]> fresh = new LinkedHashMap<>();
        for (int i = seq; i < seq + settings.sealAhead && i <= app.written(p); i++) {
            if (outbox.get(p.who.id, i) == null) {
                ByteArrayOutputStream plain = new ByteArrayOutputStream();
                DataOutputStream d = new DataOutputStream(plain);
                d.writeInt(i);
                d.writeLong(app.writtenAt(p, i));
                d.write(app.item(p, i));
                fresh.put(i, next.encrypt(keys, plain.toByteArray()));
            }
        }
        save(p, next); // first: a crash after this costs unused keys, a crash before it would use a key twice
        for (Map.Entry<Integer, byte[]> e : fresh.entrySet()) {
            outbox.put(p.who.id, e.getKey(), e.getValue());
        }
        return fresh.get(seq);
    }

    /** The peer cannot read our items as they are encrypted now. The ratchet has already been told to start again. */
    private void encryptAgain(Peer p) {
        outbox.clear(p.who.id);
        mailboxes.forgetDeposits(p.who.id);
        p.restartedAt = timestamp();
        log("SESSION_RESTART " + p.label());
    }

    // ---- Reading packets -----------------------------------------------------------------------

    /** What became of a packet. */
    private static final class Outcome {
        static final Outcome NOT_FOR_US = new Outcome(null, true);
        final String from; // who sent it, or null if we ignored it
        final boolean done; // false if its item should come again later

        Outcome(String from, boolean done) {
            this.from = from;
            this.done = done;
        }
    }

    /** True if the mailbox may forget the packet: taken now or before, not for us, or unreadable. False if it comes too early. */
    boolean acceptFromMailbox(byte[] bytes) {
        try {
            return take(bytes, "MAILBOX").done;
        } catch (IOException e) {
            return false; // we could not save it
        } catch (Exception e) {
            return true; // damaged or forged
        }
    }

    /** Takes a packet that came by this route. Returns who sent it, or null if we ignored it. */
    public String accept(byte[] bytes, String route) throws Exception {
        return take(bytes, route).from;
    }

    private Outcome take(byte[] bytes, String route) throws Exception {
        if (bytes.length < Identity.MIN_PACKET || bytes.length > MAX_PACKET || !Identity.dest(bytes).equals(me.id)) {
            return Outcome.NOT_FOR_US;
        }
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(me.open(bytes)));
        String card = d.readUTF();
        if (card.isEmpty()) {
            return new Outcome(relay == null || route.equals("RELAY") ? null
                    : relay.control(d, Identity.source(bytes), Identity.senderKey(bytes)), true);
        }
        Identity from = Identity.fromCard(card);
        if (!Arrays.equals(from.pub, Identity.senderKey(bytes)) || route.equals("RELAY") && !peers.containsKey(from.id)) {
            return Outcome.NOT_FOR_US;
        }
        int flags = d.readUnsignedByte();
        byte[] code = readIf(d, flags, HAS_INVITE, ContactLink.INVITE);
        byte[] sessionIdentity = readIf(d, flags, HAS_START_KEY, OwnKeys.KEY);
        byte[] startKey = readIf(d, flags, HAS_START_KEY, OwnKeys.KEY);
        byte[] unread = readIf(d, flags, HAS_UNREAD, Ratchet.DIGEST);
        int ack = d.readInt(), seq = d.readInt();
        byte[] item = new byte[seq > 0 ? d.readUnsignedShort() : 0];
        d.readFully(item);
        String addresses = d.readUTF();
        if (addresses.length() > MAX_ADDRESSES) {
            return Outcome.NOT_FOR_US;
        }

        Peer p = letIn(from, code);
        if (p == null || p.access == Access.BLOCKED) {
            return Outcome.NOT_FOR_US;
        }
        learnKeys(p, sessionIdentity, startKey);
        acknowledged(p, ack, route);
        peerCannotRead(p, unread);
        boolean done = seq <= p.received || seq == p.received + 1 && receive(p, seq, item, route);

        if (d.available() > 0) {
            try {
                mailboxes.learn(d, from, !route.equals("MAILBOX"), answers(p));
            } catch (Exception e) {
                log("MAILBOX_HINT_ERROR");
            }
        }
        if (relay != null && answers(p) && !route.equals("RELAY") && d.available() > 0) {
            try {
                relay.learn(d, from);
            } catch (Exception e) {
                log("RELAY_HINT_ERROR");
            }
        }
        if (net != null) {
            net.seen(p.who.id, addresses, route, seq > 0);
        }
        return new Outcome(p.who.id, done);
    }

    /** Who wrote to us; null if it is a stranger without a code that works. */
    private Peer letIn(Identity from, byte[] code) throws Exception {
        Peer p = peers.get(from.id);
        if (p == null && files.isUnreadable(from.id + PEER_SUFFIX)) {
            throw new IOException("The files of this peer need a later version");
        }
        if (code == null) {
            return p;
        }
        if (invites.use(code, from.id)) {
            if (p == null) {
                return introduce(from, Access.OPEN);
            }
            open(p);
            app.came(p, true);
        } else if (p == null && MessageDigest.isEqual(code, publicCode)) {
            makeRoomForStranger();
            return introduce(from, Access.SILENT);
        }
        return p;
    }

    private Peer introduce(Identity from, Access access) throws Exception {
        Peer p = make(from, access);
        try {
            app.came(p, access == Access.OPEN);
        } catch (Exception e) {
            forget(p);
            throw e;
        }
        return p;
    }

    private static byte[] readIf(DataInputStream d, int flags, int flag, int length) throws IOException {
        if ((flags & flag) == 0) {
            return null;
        }
        byte[] bytes = new byte[length];
        d.readFully(bytes);
        return bytes;
    }

    private void learnKeys(Peer p, byte[] sessionIdentity, byte[] startKey) throws IOException {
        if (sessionIdentity == null) {
            return;
        }
        Ratchet next = p.ratchet.copy();
        Ratchet.Learned learned = next.learn(sessionIdentity, startKey);
        if (learned == Ratchet.Learned.REFUSED) {
            if (!p.keysRefused) {
                p.keysRefused = true; // once is enough for the log
                log("KEYS_REFUSED " + p.label());
            }
        } else if (learned != Ratchet.Learned.NOTHING) {
            boolean startOver = learned == Ratchet.Learned.NEW_IDENTITY && p.ratchet.peerIdentity != null;
            save(p, next);
            if (startOver) {
                encryptAgain(p);
            }
        }
    }

    private void acknowledged(Peer p, int ack, String route) throws IOException {
        int before = p.ack;
        byte[] invite = p.invite;
        if (ack <= before || ack > app.written(p)) {
            return;
        }
        Ratchet next = p.ratchet;
        if (!p.ratchet.ready || invite != null) {
            next = p.ratchet.copy();
            next.works();
        }
        p.ack = ack;
        p.invite = null; // it came with the item
        try {
            save(p, next);
        } catch (IOException e) {
            p.ack = before;
            p.invite = invite;
            throw e;
        }
        outbox.drop(p.who.id, p.ack);
        app.acknowledged(p, before);
        log("ACK " + p.label() + " #" + p.ack + " " + route);
        if (net != null) {
            net.talked(p.who.id);
        }
    }

    /** The peer names an item it has no key for. If that is what we would send now, we start a new session. */
    private void peerCannotRead(Peer p, byte[] unread) throws Exception {
        byte[] item = unread == null ? null : outbox.get(p.who.id, p.ack + 1);
        if (item == null || !Arrays.equals(Ratchet.digest(item), unread) || timestamp() - p.restartedAt < settings.sessionRestartGapMs) {
            return;
        }
        Ratchet next = p.ratchet.copy();
        next.restart();
        save(p, next);
        encryptAgain(p);
    }

    /** The next item of a peer. False if a mailbox has to keep it because the app does not want it yet. */
    private boolean receive(Peer p, int seq, byte[] item, String route) throws Exception {
        Ratchet next = p.ratchet.copy();
        DataInputStream plain;
        try {
            plain = new DataInputStream(new ByteArrayInputStream(next.decrypt(keys, item)));
        } catch (Ratchet.Unreadable e) {
            cannotRead(p, seq, item);
            return true;
        }
        if (plain.readInt() != seq) {
            return true; // the peer is broken: it put an item under another number
        }
        long time = plain.readLong();
        byte[] bytes = new byte[plain.available()];
        plain.readFully(bytes);
        if (!app.receive(p, seq, time, bytes, route)) {
            return false; // the ratchet stays as it was, so the same item can be read later
        }
        p.received = seq;
        try {
            save(p, next);
        } catch (IOException e) {
            p.ratchet = next; // the app has the item; from older keys the next one can be read too
            log("SESSION_WRITE_ERROR");
        }
        if (net != null) {
            net.talked(p.who.id);
        }
        return true;
    }

    private void cannotRead(Peer p, int seq, byte[] item) throws Exception {
        byte[] digest = Ratchet.digest(item);
        if (Arrays.equals(digest, p.ratchet.unread)) {
            return;
        }
        Ratchet next = p.ratchet.copy();
        next.unread = digest;
        // An item in the middle of a session we do not have: our own items in it are likely unreadable as well.
        boolean startOver = !Ratchet.startsSession(item);
        if (startOver) {
            next.restart();
        }
        save(p, next);
        log("UNREADABLE " + p.label() + " #" + seq);
        if (startOver) {
            encryptAgain(p);
        }
    }

    /** An older way through a common friend, only in the field test build and in the simulators. See PeerRelay. */
    public void enableRelay() throws IOException {
        if (relay == null) {
            relay = new PeerRelay(this);
        }
    }

    // ---- Time and the log -----------------------------------------------------------------------

    /** Wall clock, milliseconds. */
    public long timestamp() {
        return net == null ? System.currentTimeMillis() : net.timestamp();
    }

    /** Milliseconds that only go forward, for timers. */
    long now() {
        return net == null ? System.nanoTime() / 1000000 : net.now();
    }

    private void readLog() {
        if (files.has(LOG_FILE)) {
            try {
                trace.append(new String(files.vault.read(files.file(LOG_FILE)), StandardCharsets.UTF_8));
            } catch (IOException e) {
                // The app stopped in the middle of writing it. The log starts again.
            }
        }
    }

    /** Adds a line. Never put a name, a text, an id or an address here: users send the log to others. */
    public void log(String event) {
        synchronized (lock) {
            if (diagnostics != null) {
                diagnostics.accept(event);
            }
            trace.append(timestamp()).append(' ').append(event).append('\n');
            if (trace.length() > LOG_LENGTH) {
                trace.delete(0, trace.indexOf("\n", LOG_CUT) + 1);
            }
            try {
                Files.write(files.file(LOG_FILE).toPath(), files.vault.seal(LOG_FILE, Identity.utf(trace.toString())));
            } catch (IOException ignored) {
                // The log is best effort.
            }
        }
    }

    public String logs() {
        return trace.toString();
    }

    /**
     * Only in the field test build: lets the report join the logs of two
     * devices. Both compute the same tag only if their safety numbers are equal.
     */
    private void logPair(Peer p) {
        if (diagnostics == null || !p.ratchet.confirmed) {
            return;
        }
        try {
            String tag = Identity.b64(Arrays.copyOf(Identity.hash(Identity.utf(safetyNumber(p))), PAIR_TAG));
            log("PAIR " + p.label() + " " + tag + " sent=" + app.written(p) + " received=" + p.received);
        } catch (Exception e) {
            log("PAIR_ERROR");
        }
    }

    // ---- For the mailboxes ------------------------------------------------------------------------

    private final class MailboxHost implements Mailboxes.Host {
        public Identity identity() {
            return me;
        }

        public boolean online() {
            return web && !type.equals("OFFLINE");
        }

        public boolean metered() {
            return type.equals("CELL");
        }

        public long now() {
            return Node.this.now();
        }

        public long wall() {
            return timestamp();
        }

        public void log(String event) {
            Node.this.log(event);
        }

        public String label(String friend) {
            Peer p = peers.get(friend);
            return p == null ? "p0" : p.label();
        }

        public List<String> friends() {
            return Arrays.asList(ids());
        }

        public boolean knows(String peer) {
            return peers.containsKey(peer);
        }

        public List<Mailboxes.Unacknowledged> unacknowledged(String friend) {
            Peer p = peers.get(friend);
            List<Mailboxes.Unacknowledged> out = new ArrayList<>();
            if (p.ratchet.canEncrypt()) {
                for (int i = p.ack + 1; i <= app.written(p); i++) {
                    out.add(new Mailboxes.Unacknowledged(i, app.writtenAt(p, i)));
                }
            }
            return out;
        }

        public String acknowledgement(String friend) {
            Peer p = peers.get(friend);
            return p.received + (p.ratchet.unread == null ? "" : "!" + Identity.b64(p.ratchet.unread));
        }

        public byte[] seal(String friend, int number) throws Exception {
            return packetFor(friend, number);
        }

        public boolean takeFromMailbox(byte[] packet) {
            return acceptFromMailbox(packet);
        }

        public InetSocketAddress liveDirectPath(String friend) {
            if (net == null) {
                return null;
            }
            Net.Path p = net.paths.get(friend);
            return p != null && p.directFresh(net.now()) ? p.direct : null;
        }

        public String addresses() {
            return net == null ? "" : net.addressKey();
        }

        public boolean talking(String friend) {
            return net != null && net.talking(friend);
        }
    }
}
