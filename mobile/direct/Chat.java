package mesh.direct;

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
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.Date;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * The app's state: our profile, private chats, groups and channels, and what
 * the screens show of them.
 *
 * A private chat is two numbered streams of items, one each way. A packet
 * carries who we are, the last item we received in order (the
 * acknowledgement), at most one item, and our outside UDP addresses. After that
 * come optional blocks: our mailbox record ('M'), relay grants.
 *
 * There are two layers of encryption. The outer one (Identity.seal) covers the
 * whole packet. The item inside is encrypted once more with keys that change
 * all the time (Ratchet), so an old item cannot be read even by someone who
 * steals our keys later. SECURITY.md explains both.
 *
 * Groups (Groups.java) travel as items in private streams. Channels
 * (Channels.java) do not use private streams at all.
 *
 * All state is guarded by this object's lock; the Net thread and the screens
 * both take it.
 */
final class Chat {
    static final int MAIL_TAKE = 0, MAIL_KEEP = 1;
    static final int MAX_PACKET = 4096;
    private static final String LOG_FILE = "events.log";
    /**
     * The format of our files, the first number in each of them. A version that changes the format of any file
     * raises it and keeps reading every earlier one: ACCEPTANCE.md, "История после обновления".
     */
    private static final int FILE_VERSION = 1;
    private static final int HAS_INVITE = 1, HAS_START_KEY = 2, HAS_UNREAD = 4; // what follows in a packet
    private static final int MAX_ADDRESSES = 512; // characters
    private static final int PAIR_TAG = 8; // bytes
    static final String PROFILE_FILE = "profile";
    private static final Pattern LINK = Pattern.compile("mesh://[a-z]+/[A-Za-z0-9/_-]+");
    private static final String CHAT_SUFFIX = ".chat", SESSION_SUFFIX = ".session";

    static final class Msg {
        final boolean own;
        final int seq;
        final long time;
        final Content content;
        final String text; // what an older client shows

        Msg(boolean own, int seq, long time, Content content) {
            this.own = own;
            this.seq = seq;
            this.time = time;
            this.content = content;
            this.text = content.fallback();
        }

        boolean isPrivate() {
            return content.kind != Content.GROUP_STATE && content.kind != Content.GROUP_POST && content.kind != Content.GROUP_LEAVE;
        }

        boolean visible() {
            return content.standsAlone();
        }
    }

    /** How far we let a peer in. */
    enum Status {
        CONTACT, // the user added or accepted them
        REQUEST, // they wrote to us, and the user has not answered yet
        HIDDEN, // only a member of a group we share
        BLOCKED
    }

    static final class Peer {
        final Identity who;
        final int number; // for the log
        Status status;
        long since; // when they appeared here
        boolean silent; // a stranger with our public link: until the user accepts them, nothing tells them that we are here
        boolean invited; // came with a personal invitation
        boolean verified; // the user compared the safety number
        byte[] invite; // the code from their link; we show it until they acknowledge an item. Null if we met in another way
        Ratchet ratchet;
        final ArrayList<Msg> messages = new ArrayList<>(), sent = new ArrayList<>();
        int received, ack, read, readScheduled;
        String state = "Ищем связь…";
        long restartedAt = Long.MIN_VALUE / 2;
        boolean keysRefused;

        Peer(int number, Identity id, Status status, Ratchet ratchet) {
            this.number = number;
            who = id;
            this.status = status;
            this.ratchet = ratchet;
        }
    }

    /** One line of a conversation on screen. */
    static final class Entry {
        Content.Ref ref; // what a reaction points at; null if it cannot have one
        boolean own;
        String author = "";
        long time;
        String text = "";
        File picture; // a complete picture, encrypted: read it with picture(). Or null
        String note = ""; // e.g. "картинка загружается, 40%"
        String delivery = "";
        String reactions = ""; // "👍 2  ❤ 1"
        String myReaction = "";
    }

    final File root;
    private final Vault vault;
    private final Outbox outbox;
    final Map<String, Peer> peers = new LinkedHashMap<>();
    final Net net;
    PeerRelay relay;
    final Settings settings;
    final Mailboxes mailboxes;
    final MediaFiles media;
    final Groups groups;
    final Channels channels;
    private final Consumer<String> diagnostics;
    final Set<String> unreadableFiles = new HashSet<>();
    private final ExecutorService storage = Executors.newSingleThreadExecutor(r -> {
        Thread t = new Thread(r, "mesh-storage");
        t.setDaemon(true);
        return t;
    });
    Identity me;
    private OwnKeys keys;
    private byte[] publicCode; // the code in our public link
    final Invites invites;
    private int numbers; // how many peers have got a number
    private long keysRenewed; // wall clock
    boolean web;
    String type = "OTHER";
    private Object networkIdentity;
    final StringBuilder trace = new StringBuilder();
    private final Map<String, String> transcripts = new HashMap<>();
    private final Map<String, List<Entry>> entries = new HashMap<>();

    Chat(File dir) throws Exception {
        this(dir, true);
    }

    Chat(File dir, boolean online) throws Exception {
        this(dir, online ? Net::new : null, true);
    }

    // Keep the application state machine and persistence intact under an injected transport.
    Chat(File dir, Function<Chat, Net> transport, boolean threaded) throws Exception {
        this(dir, transport, threaded, null, Vault.UNPROTECTED);
    }

    Chat(File dir, Function<Chat, Net> transport, boolean threaded, Consumer<String> diagnostics,
            Vault.KeyProtector protector) throws Exception {
        this.diagnostics = diagnostics;
        root = dir;
        Files.createDirectories(dir.toPath());
        vault = Vault.open(dir, protector);
        outbox = new Outbox(root);
        File history = new File(root, LOG_FILE);
        if (history.isFile()) {
            try {
                trace.append(new String(vault.read(history), StandardCharsets.UTF_8));
            } catch (IOException e) {
                // The app stopped in the middle of writing it. The log starts again.
            }
        }
        settings = loadSettings();
        media = new MediaFiles(root, vault);
        mailboxes = new Mailboxes(new MailboxHost(), settings);
        groups = new Groups(this);
        invites = new Invites(this);
        channels = new Channels(this, mailboxes, settings);
        File own = new File(root, PROFILE_FILE);
        if (own.exists()) {
            try (DataInputStream d = input(own)) {
                String card = d.readUTF();
                PrivateKey sk = KeyFactory.getInstance("EC").generatePrivate(new PKCS8EncodedKeySpec(Identity.decode(d.readUTF())));
                me = Identity.fromCard(card, sk);
                web = d.readBoolean();
                publicCode = Identity.decode(d.readUTF());
                keys = OwnKeys.load(d.readUTF());
                keysRenewed = d.readLong();
            }
            File[] files = dir.listFiles((a, b) -> b.endsWith(CHAT_SUFFIX));
            if (files == null) {
                throw new IOException();
            }
            for (File f : files) {
                try {
                    Peer p = loadPeer(f);
                    peers.put(p.who.id, p);
                } catch (Exception e) {
                    unreadableFiles.add(f.getName());
                }
            }
            groups.load();
            channels.load();
            invites.load();
        }
        net = transport == null ? null : transport.apply(this);
        log("VERSION " + BuildInfo.VERSION);
        log("START contacts=" + peers.size() + " unreadable=" + unreadableFiles.size() + " pairs=" + confirmedPeers());
        for (Peer p : peers.values()) {
            logPair(p);
        }
        if (net != null && threaded) {
            net.start();
        }
    }

    // ---- Files --------------------------------------------------------------------------

    /** A file written by write(). */
    DataInputStream input(File f) throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(vault.read(f)));
        int version = d.readUnsignedShort();
        if (version != FILE_VERSION) {
            throw new IOException(f.getName() + " has format " + version);
        }
        return d;
    }

    interface Writer {
        void save(DataOutputStream d) throws IOException;
    }

    void write(String file, Writer w) throws IOException {
        if (unreadableFiles.contains(file)) {
            throw new IOException("Not overwriting " + file + ": a later version may be able to read it");
        }
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        DataOutputStream d = new DataOutputStream(bytes);
        d.writeShort(FILE_VERSION);
        w.save(d);
        vault.write(new File(root, file), bytes.toByteArray());
    }

    /** Saves the keys of a chat first: an item must not leave us, or be shown, with keys that a crash would bring back. */
    private void saveRatchet(Peer p, Ratchet next) throws IOException {
        write(p.who.id + SESSION_SUFFIX, d -> {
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

    private void loadRatchet(Peer p) throws IOException {
        try (DataInputStream d = input(new File(root, p.who.id + SESSION_SUFFIX))) {
            byte[] code = new byte[d.readUnsignedByte()];
            d.readFully(code);
            p.invite = code.length == 0 ? null : code;
            p.ratchet.load(d);
        }
    }

    void save(Peer p) throws IOException {
        write(p.who.id + CHAT_SUFFIX, d -> {
            d.writeUTF(p.who.card());
            d.writeByte(p.status.ordinal());
            d.writeLong(p.since);
            d.writeBoolean(p.silent);
            d.writeBoolean(p.invited);
            d.writeBoolean(p.verified);
            d.writeInt(p.ack);
            d.writeInt(p.read);
            d.writeInt(p.messages.size());
            for (Msg m : p.messages) {
                d.writeBoolean(m.own);
                d.writeInt(m.seq);
                d.writeLong(m.time);
                byte[] content = m.content.toBytes(false);
                d.writeShort(content.length);
                d.write(content);
            }
        });
    }

    private Peer loadPeer(File f) throws Exception {
        try (DataInputStream d = input(f)) {
            Identity who = Identity.fromCard(d.readUTF());
            Peer p = new Peer(++numbers, who, Status.values()[d.readUnsignedByte()], new Ratchet(me.id, who.id));
            p.since = d.readLong();
            p.silent = d.readBoolean();
            p.invited = d.readBoolean();
            p.verified = d.readBoolean();
            p.ack = d.readInt();
            p.read = d.readInt();
            p.readScheduled = p.read;
            if (!f.getName().equals(p.who.id + CHAT_SUFFIX)) {
                throw new IOException("Wrong conversation file");
            }
            int n = d.readInt();
            if (n < 0 || n > d.available() / 15) {
                throw new IOException("Invalid message count");
            }
            for (int i = 0; i < n; i++) {
                boolean own = d.readBoolean();
                int seq = d.readInt();
                long time = d.readLong();
                byte[] bytes = new byte[d.readUnsignedShort()];
                d.readFully(bytes);
                Msg m = new Msg(own, seq, time, Content.fromBytes(bytes));
                p.messages.add(m);
                if (own) {
                    p.sent.add(m);
                } else {
                    p.received++;
                }
            }
            if (p.ack < 0 || p.ack > p.sent.size() || p.read < 0 || p.read > p.received || d.read() != -1) {
                throw new IOException("Invalid conversation");
            }
            loadRatchet(p);
            outbox.drop(p.who.id, p.ack);
            return p;
        }
    }

    // Settings for field tests come from mesh.properties; a bad file is logged and the defaults are used.
    private Settings loadSettings() {
        try {
            return Settings.load(root);
        } catch (IOException e) {
            log("SETTINGS_ERROR " + e.getMessage());
            return new Settings();
        }
    }

    // ---- Profile --------------------------------------------------------------------------

    synchronized String name() {
        return me == null ? "" : me.display;
    }

    /** A link for one person, who becomes a contact at once. With our mailbox nodes if we have them. */
    synchronized String invitation() throws IOException {
        return ContactLink.write(me, invites.create(), keys, mailboxes.announcedNodes());
    }

    /** The public link: whoever has it can ask to be a contact. It does not name our own address if it can do without. */
    synchronized String link() {
        if (me == null) {
            return "";
        }
        List<Mailboxes.Box> others = mailboxes.announcedNodes();
        others.removeIf(node -> node.name.equals(me.id));
        return ContactLink.write(me, publicCode, keys, others.isEmpty() ? mailboxes.announcedNodes() : others);
    }

    /** Whoever has the old public link and is not in our chats yet cannot write to us any more. */
    synchronized void replaceLink() throws IOException {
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

    /** The link has leaked: drops everyone who waits for an answer, and makes the link useless. */
    synchronized void rejectAllAndReplaceLink() throws IOException {
        replaceLink();
        for (Peer p : waitingStrangers()) {
            forget(p);
        }
        log("REQUESTS_REJECTED");
    }

    synchronized boolean tooManyRequests() {
        return waitingStrangers().size() >= settings.requestsSuspicious;
    }

    /** Everyone a stranger can come with a code from: the public link and the personal invitations. */
    List<byte[]> codes() {
        List<byte[]> out = invites.codes();
        out.add(publicCode);
        return out;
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

    /** What to tell the user about a link from invitation() or link(). */
    synchronized String linkAdvice(boolean personal) {
        String advice = personal ? Texts.invitationAdvice(settings.inviteMs) : Texts.PUBLIC_LINK;
        return !web ? advice : advice + " " + (mailboxes.announcedNodes().isEmpty() ? Texts.NO_NODES_IN_LINK : Texts.NODES_IN_LINK);
    }

    synchronized void setup(String name, boolean internet) throws Exception {
        if (me != null) {
            throw new IOException("Профиль уже создан");
        }
        Identity made = Identity.make(name.trim());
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
        profileChanged();
    }

    private void saveProfile() throws IOException {
        write(PROFILE_FILE, d -> {
            d.writeUTF(me.card());
            d.writeUTF(Identity.b64(me.secret.getEncoded()));
            d.writeBoolean(web);
            d.writeUTF(Identity.b64(publicCode));
            d.writeUTF(keys.save());
            d.writeLong(keysRenewed);
        });
    }

    private void profileChanged() {
        log("INTERNET=" + web);
        if (net != null) {
            net.reset();
        }
    }

    synchronized boolean internet() {
        return web;
    }

    synchronized void internet(boolean enabled) {
        if (me == null || web == enabled) {
            return;
        }
        web = enabled;
        try {
            saveProfile();
            profileChanged();
        } catch (IOException e) {
            web = !enabled;
            log("PROFILE_WRITE_ERROR");
        }
    }

    synchronized void network(String value) {
        network(value, null);
    }

    synchronized void network(String value, Object identity) {
        if (!type.equals(value) || !Objects.equals(networkIdentity, identity)) {
            type = value;
            networkIdentity = identity;
            log("NETWORK " + value);
            if (net != null) {
                net.reset();
            }
        }
    }

    // ---- Contacts ---------------------------------------------------------------------------

    /** A link the user pasted. */
    synchronized String add(String text) throws Exception {
        ContactLink link = ContactLink.parse(text.trim(), me);
        Peer p = peer(link.who, Status.CONTACT);
        if (p.status == Status.BLOCKED) {
            throw new IOException("Этот контакт заблокирован. Сначала разблокируйте его.");
        }
        acceptRequest(p.who.id);
        p.invite = link.invite; // also if we have met in a group: with it we become their contact
        Ratchet next = p.ratchet.copy();
        boolean startOver = !p.ratchet.ready && next.learn(link.sessionIdentity, link.startKey) == Ratchet.Learned.NEW_IDENTITY
                && p.ratchet.peerIdentity != null; // otherwise nothing is encrypted yet
        saveRatchet(p, next);
        if (startOver) {
            encryptAgain(p);
        }
        mailboxes.learnFromLink(p.who.id, link.nodes);
        return p.who.id;
    }

    /** The peer with this identity; a new one gets this status. */
    synchronized Peer peer(Identity who, Status status) throws Exception {
        if (me.id.equals(who.id)) {
            throw new IOException("Это твоя ссылка");
        }
        if (unreadableFiles.contains(who.id + CHAT_SUFFIX)) {
            throw new IOException("Conversation needs recovery");
        }
        Peer p = peers.get(who.id);
        if (p == null) {
            p = new Peer(++numbers, who, status, new Ratchet(me.id, who.id));
            p.since = timestamp();
            p.silent = status == Status.REQUEST;
            saveRatchet(p, p.ratchet);
            save(p);
            peers.put(who.id, p);
            log("ADD p" + p.number + (status == Status.CONTACT ? "" : " " + status.name().toLowerCase(Locale.ROOT)));
        } else if (p.silent && status == Status.HIDDEN) {
            p.silent = false; // a friend has put both of us into one group
            save(p);
        }
        return p;
    }

    synchronized boolean isRequest(String id) {
        Peer p = peers.get(id);
        return p != null && p.status == Status.REQUEST;
    }

    synchronized boolean isContact(String id) {
        Peer p = peers.get(id);
        return p != null && p.status == Status.CONTACT;
    }

    /** Those who came with the public link and wait for the user's answer, the oldest first. */
    private List<Peer> waitingStrangers() {
        List<Peer> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.silent && p.status == Status.REQUEST) {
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
    private void makeRoomForRequest() throws IOException {
        List<Peer> waiting = waitingStrangers();
        for (int i = 0; i <= waiting.size() - settings.requestsMax; i++) {
            forget(waiting.get(i));
            log("REQUEST_DROPPED");
        }
    }

    /** As if the peer had never written. Only for someone who shares no group with us. */
    private void forget(Peer p) throws IOException {
        String id = p.who.id;
        Files.deleteIfExists(new File(root, id + CHAT_SUFFIX).toPath()); // first: without it the rest is not loaded
        Files.deleteIfExists(new File(root, id + SESSION_SUFFIX).toPath());
        peers.remove(id);
        outbox.clear(id);
        media.forget(id);
        mailboxes.forgetFriend(id);
        if (net != null) {
            net.forget(id);
        }
        changed(id);
    }

    /** The user lets a stranger or a group member in. Groups they invited us to appear now. */
    synchronized void acceptRequest(String id) throws Exception {
        Peer p = peers.get(id);
        if (p.status == Status.CONTACT || p.status == Status.BLOCKED) {
            return;
        }
        boolean wasSilent = p.silent;
        p.silent = false; // from now on we answer
        try {
            setStatus(p, Status.CONTACT);
        } catch (IOException e) {
            p.silent = wasSilent;
            throw e;
        }
        log("ACCEPT p" + index(id));
        for (Msg m : new ArrayList<>(p.messages)) {
            if (!m.own && m.content.kind == Content.GROUP_STATE) {
                groups.receive(id, m.content, m.time);
            }
        }
    }

    /**
     * Nothing from this peer is taken, and nothing is sent to it, in shared
     * groups too. If it may have our public link, the link is replaced:
     * otherwise the same person could come back under another name.
     */
    synchronized void block(String id) throws Exception {
        Peer p = peers.get(id);
        setStatus(p, Status.BLOCKED);
        mailboxes.forgetDeposits(id);
        if (!p.invited) {
            replaceLink();
        }
        log("BLOCK p" + index(id));
    }

    synchronized void unblock(String id) throws Exception {
        Peer p = peers.get(id);
        p.silent = false;
        setStatus(p, Status.CONTACT);
        log("UNBLOCK p" + index(id));
    }

    private void setStatus(Peer p, Status status) throws IOException {
        Status old = p.status;
        p.status = status;
        try {
            save(p);
        } catch (IOException e) {
            p.status = old;
            throw e;
        }
        changed(p.who.id);
    }

    synchronized List<String> blocked() {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.status == Status.BLOCKED) {
                out.add(p.who.id);
            }
        }
        return out;
    }

    /** What to tell the user before they accept a stranger. */
    synchronized String requestNotice(String id) {
        String name = peers.get(id).who.display;
        boolean haveSameName = false;
        for (Peer p : peers.values()) {
            haveSameName |= p.status == Status.CONTACT && p.who.display.trim().equalsIgnoreCase(name.trim());
        }
        return Texts.stranger(name, haveSameName);
    }

    /** See SafetyNumber. Null until the peer has proved that it owns its keys. */
    synchronized String safetyNumber(String id) throws Exception {
        Peer p = peers.get(id);
        return p == null || !p.ratchet.confirmed ? null
                : SafetyNumber.of(me, keys.identity(), p.who, p.ratchet.peerIdentity);
    }

    synchronized boolean isVerified(String id) {
        Peer p = peers.get(id);
        return p != null && p.verified;
    }

    synchronized void setVerified(String id, boolean verified) throws IOException {
        Peer p = peers.get(id);
        p.verified = verified;
        save(p);
        changed(id);
    }

    /** A contact link or a channel link, as the user pasted it: alone or with the text of the invitation around it. */
    synchronized String addLink(String text) throws Exception {
        Matcher found = LINK.matcher(text);
        String link = found.find() ? found.group() : text.trim();
        if (link.startsWith(Channels.LINK_PREFIX)) {
            String id = channels.follow(link);
            changed(id);
            return id;
        }
        return add(link);
    }

    /** Contacts the user added, for choosing group members. */
    synchronized List<String> contacts() {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.status == Status.CONTACT) {
                out.add(p.who.id);
            }
        }
        return out;
    }

    synchronized String createGroup(String title, List<String> peerIds) throws Exception {
        return groups.create(title, peerIds);
    }

    synchronized void leaveGroup(String id) throws Exception {
        groups.leave(id);
    }

    synchronized String createChannel(String title) throws Exception {
        return channels.create(title);
    }

    /** The link for subscribers, or null until the channel has nodes. */
    synchronized String channelLink(String id) throws IOException {
        return channels.link(id);
    }

    synchronized void unfollow(String id) {
        channels.unfollow(id);
    }

    /** The conversation on screen, or "" for none; a channel on screen is polled often. */
    synchronized void viewing(String id) {
        channels.viewing(id == null ? "" : id);
    }

    int index(String id) {
        Peer p = peers.get(id);
        return p == null ? 0 : p.number;
    }

    /** Whether we may show this peer that we are here: acknowledge, say hello, tell our address. */
    static boolean answers(Peer p) {
        return p != null && p.status != Status.BLOCKED && !p.silent;
    }

    /** Every peer the network talks to, hidden ones included. */
    synchronized String[] ids() {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (answers(p)) {
                out.add(p.who.id);
            }
        }
        return out.toArray(new String[0]);
    }

    /** What the list of chats shows: requests, contacts, groups, channels. */
    synchronized String[] conversations() {
        List<String> out = new ArrayList<>();
        for (Status shown : new Status[]{Status.REQUEST, Status.CONTACT}) {
            for (Peer p : peers.values()) {
                if (p.status == shown) {
                    out.add(p.who.id);
                }
            }
        }
        for (Groups.Group g : groups.all.values()) {
            if (g.known() && !g.left) {
                out.add(g.id);
            }
        }
        out.addAll(channels.ids());
        return out.toArray(new String[0]);
    }

    synchronized boolean isGroup(String id) {
        return groups.all.containsKey(id);
    }

    synchronized boolean isChannel(String id) {
        return channels.has(id);
    }

    /** False for a channel we only follow and for someone we have not accepted. */
    synchronized boolean canWrite(String id) {
        return channels.has(id) ? channels.owns(id) : !peers.containsKey(id) || isContact(id);
    }

    synchronized String title(String id) {
        Peer p = peers.get(id);
        if (p != null) {
            return p.who.display + (p.verified ? " ✓" : "") + " · " + id.substring(0, 6);
        }
        Groups.Group g = groups.all.get(id);
        if (g != null) {
            return g.title;
        }
        return channels.title(id);
    }

    synchronized String status(String id) {
        Peer p = peers.get(id);
        if (p != null) {
            return p.status == Status.REQUEST ? Texts.WANTS_TO_WRITE
                    : p.invited && p.sent.isEmpty() ? Texts.CAME_BY_INVITATION
                    : p.invite != null && !p.ratchet.confirmed ? Texts.NO_ANSWER_YET
                    : p.state;
        }
        Groups.Group g = groups.all.get(id);
        if (g != null) {
            return "Группа · участников: " + g.members.size();
        }
        return channels.status(id);
    }

    synchronized int unread(String id) {
        Peer p = peers.get(id);
        if (p != null) {
            int n = 0;
            for (Msg m : p.messages) {
                if (!m.own && m.seq > p.read && m.visible()) {
                    n++;
                }
            }
            return n;
        }
        Groups.Group g = groups.all.get(id);
        if (g != null) {
            int n = 0;
            for (int i = g.read; i < g.posts.size(); i++) {
                if (isShownPost(g.posts.get(i).content)) {
                    n++;
                }
            }
            return n;
        }
        return channels.unread(id);
    }

    synchronized void read(String id) {
        Groups.Group g = groups.all.get(id);
        if (g != null) {
            if (g.read < g.posts.size()) {
                g.read = g.posts.size();
                saveGroupLater(g);
            }
            return;
        }
        if (channels.has(id)) {
            channels.read(id);
            return;
        }
        Peer p = peers.get(id);
        int target = p.received;
        if (target <= p.readScheduled || storage.isShutdown()) {
            return;
        }
        p.readScheduled = target;
        storage.execute(() -> markRead(id, target));
    }

    private synchronized void markRead(String id, int target) {
        Peer p = peers.get(id);
        int old = p.read;
        if (target <= old) {
            return;
        }
        p.read = target;
        try {
            save(p);
        } catch (IOException e) {
            p.read = old;
            if (p.readScheduled == target) {
                p.readScheduled = old;
            }
            log("READ_MARK_ERROR");
        }
    }

    private void saveGroupLater(Groups.Group g) {
        if (!storage.isShutdown()) {
            storage.execute(() -> {
                synchronized (this) {
                    try {
                        groups.save(g);
                    } catch (IOException e) {
                        log("READ_MARK_ERROR");
                    }
                }
            });
        }
    }

    // ---- Sending ----------------------------------------------------------------------------

    synchronized void send(String id, String text) throws Exception {
        if (text.trim().isEmpty() || text.length() > Content.MAX_TEXT) {
            throw new IOException("Сообщение от 1 до 500 символов");
        }
        send(id, Content.text(text));
    }

    /** Sends one item to a contact, a group, or our own channel. */
    synchronized void send(String id, Content content) throws Exception {
        Peer p = peers.get(id);
        if (p != null) {
            if (p.status != Status.CONTACT) {
                throw new IOException("Сначала примите контакт");
            }
            enqueue(p, content);
        } else if (groups.all.containsKey(id)) {
            groups.post(id, content);
        } else {
            channels.post(id, content);
        }
    }

    /**
     * Sends a picture, already scaled and compressed by the screen to at most
     * Settings.mediaMaxBytes: one header item, then the bytes in parts.
     */
    synchronized void sendPicture(String id, byte[] picture, String mime, String caption) throws Exception {
        if (picture.length == 0 || picture.length > settings.mediaMaxBytes || !mime.startsWith("image/")) {
            throw new IOException("Картинка не больше " + settings.mediaMaxBytes / 1000 + " КБ");
        }
        if (caption.length() > Content.MAX_TEXT) {
            throw new IOException("Подпись до 500 символов");
        }
        byte[] mediaId = Identity.random(8);
        String author = channels.has(id) ? id : me.id;
        media.save(author, mediaId, picture);
        send(id, Content.mediaHeader(mediaId, mime, picture.length, caption));
        for (int offset = 0; offset < picture.length; offset += Content.MEDIA_PART) {
            send(id, Content.mediaData(mediaId, offset, Math.min(Content.MEDIA_PART, picture.length - offset)));
        }
    }

    /** Puts our reaction on an item; an empty emoji takes it back. */
    synchronized void react(String id, Content.Ref target, String emoji) throws Exception {
        if (emoji.length() > Content.MAX_EMOJI) {
            throw new IOException("Слишком длинная реакция");
        }
        if (channels.has(id)) {
            channels.react(id, target.number, emoji);
        } else {
            send(id, Content.reaction(target, emoji));
        }
    }

    /** Runs slow work (saving a picture, a group post to many members) off the screen's thread. */
    void async(Task task, Consumer<Exception> done) {
        if (storage.isShutdown()) {
            done.accept(new IOException("Conversation closed"));
            return;
        }
        storage.execute(() -> {
            Exception failure = null;
            try {
                task.run();
            } catch (Exception e) {
                failure = e;
            }
            done.accept(failure);
        });
    }

    interface Task {
        void run() throws Exception;
    }

    synchronized void sendAsync(String id, String text, Consumer<Exception> done) {
        async(() -> send(id, text), done);
    }

    /** Adds an item to our stream to a peer and saves it. */
    void enqueue(Peer p, Content content) throws Exception {
        Msg m = new Msg(true, p.sent.size() + 1, timestamp(), content);
        p.messages.add(m);
        p.sent.add(m);
        try {
            save(p);
        } catch (IOException e) {
            p.messages.remove(m);
            p.sent.remove(m);
            throw e;
        }
        changed(p.who.id);
        log("QUEUE p" + index(p.who.id) + " #" + m.seq + partMark(content));
    }

    synchronized void enableRelay() throws IOException {
        if (relay == null) {
            relay = new PeerRelay(this);
        }
    }

    // ---- Packets ----------------------------------------------------------------------------

    synchronized byte[] packet(String id, boolean include) throws Exception {
        return packet(id, include, true);
    }

    synchronized byte[] packet(String id, boolean include, boolean announce) throws Exception {
        Peer p = peers.get(id);
        return build(p, include && p.ack < p.sent.size() ? p.ack + 1 : 0, announce, net == null || !announce ? "" : net.addressesToTell());
    }

    /** A packet to leave in a friend's mailbox: item seq, or none if 0. */
    synchronized byte[] packetFor(String id, int seq) throws Exception {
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
        for (int i = seq; i < seq + settings.sealAhead && i <= p.sent.size(); i++) {
            if (outbox.get(p.who.id, i) == null) {
                Msg m = p.sent.get(i - 1);
                ByteArrayOutputStream plain = new ByteArrayOutputStream();
                DataOutputStream d = new DataOutputStream(plain);
                d.writeInt(i);
                d.writeLong(m.time);
                d.write(withData(m.content).toBytes(true));
                fresh.put(i, next.encrypt(keys, plain.toByteArray()));
            }
        }
        saveRatchet(p, next); // first: a crash after this costs unused keys, a crash before it would use a key twice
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
        log("SESSION_RESTART p" + index(p.who.id));
    }

    /** Our media part with its bytes read from disk. If the file is gone, zeros: the stream must go on. */
    private Content withData(Content c) {
        try {
            if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
                return media.withData(me.id, c);
            }
            if (c.kind == Content.GROUP_POST && c.inner.kind == Content.MEDIA && !c.inner.isMediaHeader()) {
                return Content.groupPost(c.group, c.number, media.withData(me.id, c.inner));
            }
        } catch (IOException e) {
            log("MEDIA_MISSING");
            Content part = c.kind == Content.MEDIA ? c : c.inner;
            Content zeros = Content.mediaData(part.mediaId, part.offset, part.length);
            zeros.data = new byte[part.length];
            return c.kind == Content.MEDIA ? zeros : Content.groupPost(c.group, c.number, zeros);
        }
        return c;
    }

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

    // MAIL_TAKE if the mailbox may forget the packet: taken now or before, not for us, or unreadable. MAIL_KEEP if it comes too early.
    synchronized int acceptFromMailbox(byte[] bytes) {
        try {
            return take(bytes, "MAILBOX").done ? MAIL_TAKE : MAIL_KEEP;
        } catch (IOException e) {
            return MAIL_KEEP; // we could not save it
        } catch (Exception e) {
            return MAIL_TAKE; // damaged or forged
        }
    }

    /** Returns who sent the packet, or null if we ignored it. */
    synchronized String accept(byte[] bytes, String route) throws Exception {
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
        if (p == null || p.status == Status.BLOCKED) {
            return Outcome.NOT_FOR_US;
        }
        String id = p.who.id;
        learnKeys(p, sessionIdentity, startKey);
        acknowledged(p, ack, route);
        peerCannotRead(p, unread);
        boolean done = seq <= p.received || seq == p.received + 1 && !receive(p, seq, item, route);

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
            net.seen(id, addresses, route, seq > 0);
        }
        return new Outcome(id, done);
    }

    /** Who wrote to us; null if it is a stranger without a code that works. */
    private Peer letIn(Identity from, byte[] code) throws Exception {
        Peer p = peers.get(from.id);
        if (code != null && invites.use(code, from.id)) {
            if (p == null) {
                p = peer(from, Status.CONTACT);
                p.invited = true;
                save(p);
            } else {
                acceptRequest(from.id);
            }
        } else if (p == null && code != null && MessageDigest.isEqual(code, publicCode)) {
            makeRoomForRequest();
            p = peer(from, Status.REQUEST);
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
                log("KEYS_REFUSED p" + index(p.who.id));
            }
        } else if (learned != Ratchet.Learned.NOTHING) {
            boolean startOver = learned == Ratchet.Learned.NEW_IDENTITY && p.ratchet.peerIdentity != null;
            saveRatchet(p, next);
            if (startOver) {
                encryptAgain(p);
            }
        }
    }

    private void acknowledged(Peer p, int ack, String route) throws IOException {
        int old = p.ack;
        if (ack <= old || ack > p.sent.size()) {
            return;
        }
        p.ack = ack;
        try {
            save(p);
        } catch (IOException e) {
            p.ack = old;
            throw e;
        }
        if (!p.ratchet.ready || p.invite != null) {
            p.invite = null; // it came with the item
            Ratchet next = p.ratchet.copy();
            next.works();
            saveRatchet(p, next);
        }
        outbox.drop(p.who.id, p.ack);
        changed(p.who.id);
        for (int i = old; i < p.ack; i++) {
            if (p.sent.get(i).content.kind == Content.GROUP_POST) {
                changed(p.sent.get(i).content.group); // it shows how many members have the post
            }
        }
        log("ACK p" + index(p.who.id) + " #" + p.ack + " " + route);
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
        saveRatchet(p, next);
        encryptAgain(p);
    }

    /** The next item of a peer. True if it has to wait: a stranger sent too much before the user accepted it. */
    private boolean receive(Peer p, int seq, byte[] item, String route) throws Exception {
        String id = p.who.id;
        Ratchet next = p.ratchet.copy();
        DataInputStream plain;
        try {
            plain = new DataInputStream(new ByteArrayInputStream(next.decrypt(keys, item)));
        } catch (Ratchet.Unreadable e) {
            cannotRead(p, seq, item);
            return false;
        }
        if (plain.readInt() != seq) {
            return false; // the peer is broken: it put an item under another number
        }
        long time = plain.readLong();
        byte[] bytes = new byte[plain.available()];
        plain.readFully(bytes);
        Content content;
        try {
            content = Content.fromBytes(bytes);
        } catch (IOException e) {
            content = Content.unreadable(bytes);
        }
        Msg m = new Msg(false, seq, time, content);

        Status old = p.status;
        if (old == Status.HIDDEN && (m.isPrivate() || isUnknownGroup(content))) {
            p.status = Status.REQUEST; // a group member turns to us alone
        }
        if (p.status != Status.CONTACT && isUninvited(m) && uninvitedItems(p) >= settings.requestItems) {
            p.status = old;
            return true; // the ratchet stays as it was, so the same item can be read later
        }
        try {
            applyItem(p, content, time); // throws if it could not be kept; then we do not acknowledge it
            if (content.kind == Content.MEDIA && !content.isMediaHeader()) {
                content.data = null; // the bytes are in MediaFiles now
            }
            p.messages.add(m);
            p.received++;
            save(p);
        } catch (IOException e) {
            p.status = old;
            if (p.messages.remove(m)) {
                p.received--;
            }
            throw e;
        }
        try {
            saveRatchet(p, next);
        } catch (IOException e) {
            p.ratchet = next; // the item is saved; from older keys the next one can be read too
            log("SESSION_WRITE_ERROR");
        }
        changed(id);
        log("RX p" + index(id) + " #" + seq + " " + route + partMark(content));
        if (net != null) {
            net.talked(id);
        }
        return false;
    }

    /** Not a part of a group we are in with this peer. */
    private boolean isUninvited(Msg m) {
        Groups.Group g = m.isPrivate() ? null : groups.all.get(m.content.group);
        return g == null || !g.known();
    }

    private int uninvitedItems(Peer p) {
        int n = 0;
        for (Msg m : p.messages) {
            if (!m.own && isUninvited(m)) {
                n++;
            }
        }
        return n;
    }

    private boolean isUnknownGroup(Content c) {
        return c.kind == Content.GROUP_STATE && !groups.all.containsKey(c.group);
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
        saveRatchet(p, next);
        log("UNREADABLE p" + index(p.who.id) + " #" + seq);
        if (startOver) {
            encryptAgain(p);
        }
    }

    /** What a new item from a peer changes besides the peer's own stream. */
    private void applyItem(Peer p, Content c, long time) throws Exception {
        if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
            media.write(p.who.id, c);
        } else if (isUnknownGroup(c) && p.status != Status.CONTACT) {
            log("GROUP_INVITE_WAITS"); // acceptRequest() comes back to it
        } else if (c.kind == Content.GROUP_STATE || c.kind == Content.GROUP_POST || c.kind == Content.GROUP_LEAVE) {
            groups.receive(p.who.id, c, time);
        }
    }

    // ---- What the screens show ----------------------------------------------------------------

    /** Called after any change to a conversation, under this object's lock; set by the Android service to notify. */
    volatile Runnable onChange;

    void changed(String id) {
        transcripts.remove(id);
        entries.remove(id);
        Runnable listener = onChange;
        if (listener != null) {
            listener.run();
        }
    }

    /** The conversation as lines, oldest first. The same list is returned until something changes. */
    synchronized List<Entry> entries(String id) {
        List<Entry> cached = entries.get(id);
        if (cached == null) {
            cached = Collections.unmodifiableList(buildEntries(id));
            entries.put(id, cached);
        }
        return cached;
    }

    private List<Entry> buildEntries(String id) {
        Peer p = peers.get(id);
        if (p != null) {
            return privateEntries(p);
        }
        Groups.Group g = groups.all.get(id);
        if (g != null) {
            return groupEntries(g);
        }
        return channels.entries(id);
    }

    private List<Entry> privateEntries(Peer p) {
        Reactions reactions = new Reactions();
        for (Msg m : p.messages) {
            if (m.content.kind == Content.REACTION) {
                reactions.put(m.content.target, m.own ? me.id : p.who.id, m.content.emoji);
            }
        }
        List<Entry> out = new ArrayList<>();
        for (Msg m : p.messages) {
            if (!m.visible()) {
                continue;
            }
            Entry e = entry(m.content, m.own ? me.id : p.who.id, m.time);
            e.own = m.own;
            e.author = m.own ? "Вы" : p.who.display;
            e.ref = new Content.Ref("", m.own ? me.id : p.who.id, m.seq);
            if (m.own) {
                e.delivery = m.seq <= p.ack ? "доставлено" : "в очереди";
            }
            if (p.status == Status.REQUEST && m.content.isMediaHeader()) {
                e.picture = null; // a stranger decides what comes, but not what we see
                e.note = Texts.HIDDEN_PICTURE;
            }
            reactions.fill(e, me.id);
            out.add(e);
        }
        return out;
    }

    private List<Entry> groupEntries(Groups.Group g) {
        Reactions reactions = new Reactions();
        for (Groups.Post post : g.posts) {
            if (post.content.kind == Content.REACTION) {
                reactions.put(post.content.target, post.author, post.content.emoji);
            }
        }
        List<Entry> out = new ArrayList<>();
        for (Groups.Post post : g.posts) {
            if (!isShownPost(post.content)) {
                continue;
            }
            Entry e = entry(post.content, post.author, post.time);
            e.own = post.author.equals(me.id);
            e.author = groups.nameOf(g, post.author);
            e.ref = new Content.Ref(g.id, post.author, post.number);
            if (e.own) {
                e.delivery = groupDelivery(g, post.number);
            }
            reactions.fill(e, me.id);
            out.add(e);
        }
        return out;
    }

    private static boolean isShownPost(Content c) {
        return c.standsAlone();
    }

    /** "доставлено 3 из 5": members whose acknowledgement covers this post. */
    private String groupDelivery(Groups.Group g, int number) {
        int members = 0, delivered = 0;
        for (String link : g.members) {
            Peer p = peers.get(Groups.idOf(link));
            if (p == null || p.status == Status.BLOCKED) {
                continue;
            }
            members++;
            for (Msg m : p.sent) {
                if (m.content.kind == Content.GROUP_POST && m.content.group.equals(g.id) && m.content.number == number) {
                    if (m.seq <= p.ack) {
                        delivered++;
                    }
                    break;
                }
            }
        }
        return delivered == members ? "доставлено" : "доставлено " + delivered + " из " + members;
    }

    /** A line for a text or a picture written by `author`. Channels use it too. */
    Entry entry(Content c, String author, long time) {
        Entry e = new Entry();
        e.time = time;
        if (c.kind == Content.TEXT) {
            e.text = c.text;
        } else if (c.isMediaHeader()) {
            e.text = c.text;
            long have = media.have(author, c.mediaId);
            if (have >= c.total) {
                e.picture = media.file(author, c.mediaId);
            } else {
                e.note = "картинка загружается, " + (int) (100 * have / c.total) + "%";
            }
        } else {
            e.text = c.fallback();
        }
        return e;
    }

    /** The bytes of Entry.picture. */
    byte[] picture(File file) throws IOException {
        return media.read(file);
    }

    /** Latest reaction of each person to each item, folded into counts for the screen. */
    static final class Reactions {
        private final Map<String, Map<String, String>> byTarget = new HashMap<>(); // ref key -> who -> emoji

        void put(Content.Ref target, String who, String emoji) {
            Map<String, String> m = byTarget.get(target.key());
            if (m == null) {
                m = new LinkedHashMap<>();
                byTarget.put(target.key(), m);
            }
            if (emoji.isEmpty()) {
                m.remove(who);
            } else {
                m.put(who, emoji);
            }
        }

        void fill(Entry e, String me) {
            Map<String, String> m = byTarget.get(e.ref.key());
            if (m == null) {
                return;
            }
            Map<String, Integer> counts = new LinkedHashMap<>();
            for (String emoji : m.values()) {
                counts.merge(emoji, 1, Integer::sum);
            }
            e.reactions = format(counts);
            e.myReaction = m.containsKey(me) ? m.get(me) : "";
        }

        static String format(Map<String, Integer> counts) {
            StringBuilder s = new StringBuilder();
            for (Map.Entry<String, Integer> c : counts.entrySet()) {
                s.append(s.length() == 0 ? "" : "  ").append(c.getKey()).append(' ').append(c.getValue());
            }
            return s.toString();
        }
    }

    /** The conversation as plain text, for screens without pictures and for checks. */
    synchronized String transcript(String id) {
        String cached = transcripts.get(id);
        if (cached != null) {
            return cached;
        }
        StringBuilder out = new StringBuilder();
        SimpleDateFormat fmt = new SimpleDateFormat("HH:mm", Locale.ROOT);
        for (Entry e : entries(id)) {
            out.append(fmt.format(new Date(e.time))).append("   ").append(e.author);
            if (!e.delivery.isEmpty()) {
                out.append("  ·  ").append(e.delivery);
            }
            out.append("\n");
            if (e.picture != null) {
                out.append("[картинка]\n");
            } else if (!e.note.isEmpty()) {
                out.append("[").append(e.note).append("]\n");
            }
            if (!e.text.isEmpty()) {
                out.append(e.text).append("\n");
            }
            if (!e.reactions.isEmpty()) {
                out.append(e.reactions).append("\n");
            }
            out.append("\n");
        }
        String text = out.toString();
        transcripts.put(id, text);
        return text;
    }

    // ---- Logs -----------------------------------------------------------------------------------

    long timestamp() {
        return net == null ? System.currentTimeMillis() : net.timestamp();
    }

    synchronized void log(String s) {
        if (diagnostics != null) {
            diagnostics.accept(s);
        }
        trace.append(timestamp()).append(' ').append(s).append('\n');
        if (trace.length() > 90000) {
            trace.delete(0, trace.indexOf("\n", 18000) + 1);
        }
        try {
            Files.write(new File(root, LOG_FILE).toPath(), vault.seal(LOG_FILE, Identity.utf(trace.toString())));
        } catch (IOException ignored) {
            // The log is best effort.
        }
    }

    /** The field test counts messages, and a picture is one of them, not a hundred. */
    private static String partMark(Content c) {
        return c.isPicturePart() ? " part" : "";
    }

    private int confirmedPeers() {
        int n = 0;
        for (Peer p : peers.values()) {
            n += p.ratchet.confirmed ? 1 : 0;
        }
        return n;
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
            byte[] number = Identity.utf(SafetyNumber.of(me, keys.identity(), p.who, p.ratchet.peerIdentity));
            String tag = Identity.b64(Arrays.copyOf(Identity.hash(number), PAIR_TAG));
            log("PAIR p" + index(p.who.id) + " " + tag + " sent=" + p.sent.size() + " received=" + p.received);
        } catch (Exception e) {
            log("PAIR_ERROR");
        }
    }

    synchronized String logs() {
        return "Mesh Direct / " + BuildInfo.VERSION + " · UTC epoch ms · " + type + "\n" + trace;
    }

    // What the mailbox layer sees of this chat. Called under the Chat lock, from the Net thread.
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
            return net == null ? System.nanoTime() / 1000000 : net.now();
        }

        public long wall() {
            return timestamp();
        }

        public File root() {
            return root;
        }

        public DataInputStream read(File file) throws IOException {
            return input(file);
        }

        public void write(String file, Writer w) throws IOException {
            Chat.this.write(file, w);
        }

        public void log(String event) {
            Chat.this.log(event);
        }

        public String label(String friend) {
            return "p" + index(friend);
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
            for (int i = p.ratchet.canEncrypt() ? p.ack : p.sent.size(); i < p.sent.size(); i++) {
                Msg m = p.sent.get(i);
                out.add(new Mailboxes.Unacknowledged(m.seq, m.time));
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
            return acceptFromMailbox(packet) != MAIL_KEEP;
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

    synchronized void close() {
        if (net != null) {
            net.shutdown();
        }
        storage.shutdown();
        log("STOP");
    }
}
