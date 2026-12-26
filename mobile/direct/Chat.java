package mesh.direct;

import java.io.BufferedInputStream;
import java.io.BufferedOutputStream;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.net.InetSocketAddress;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.security.KeyFactory;
import java.security.PrivateKey;
import java.security.spec.PKCS8EncodedKeySpec;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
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

/**
 * The app's state: our profile, private chats, groups and channels, and what
 * the screens show of them.
 *
 * A private chat is two numbered streams of items, one each way. A packet
 * carries our back link, the last item we received in order (the
 * acknowledgement), at most one item, and our outside UDP addresses. After that
 * come optional blocks that older clients skip: the item's content if it is
 * not plain text ('C'), our mailbox record ('M'), relay grants.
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
    private static final String FILE_VERSION = "mesh-chat-2"; // version 1 files start with the contact link
    private static final int CONTENT_BLOCK = 'C';
    private static final int CONTENT_BLOCK_VERSION = 1;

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

        boolean visible() {
            return content.standsAlone();
        }
    }

    static final class Peer {
        Identity who;
        boolean contact; // false: we know them only from a group
        final ArrayList<Msg> messages = new ArrayList<>(), sent = new ArrayList<>();
        int received, ack, read, readScheduled;
        String state = "Ищем связь…";

        Peer(Identity id, boolean contact) {
            who = id;
            this.contact = contact;
        }
    }

    /** One line of a conversation on screen. */
    static final class Entry {
        Content.Ref ref; // what a reaction points at; null if it cannot have one
        boolean own;
        String author = "";
        long time;
        String text = "";
        File picture; // a complete picture, or null
        String note = ""; // e.g. "картинка загружается, 40%"
        String delivery = "";
        String reactions = ""; // "👍 2  ❤ 1"
        String myReaction = "";
    }

    final File root;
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
        this(dir, transport, threaded, null);
    }

    Chat(File dir, Function<Chat, Net> transport, boolean threaded, Consumer<String> diagnostics) throws Exception {
        this.diagnostics = diagnostics;
        root = dir;
        Files.createDirectories(dir.toPath());
        File history = new File(root, "events.txt");
        if (history.isFile()) {
            trace.append(new String(Files.readAllBytes(history.toPath()), StandardCharsets.UTF_8));
        }
        settings = loadSettings();
        media = new MediaFiles(root);
        mailboxes = new Mailboxes(new MailboxHost(), settings);
        groups = new Groups(this);
        channels = new Channels(this, mailboxes, settings);
        File own = new File(root, "profile");
        if (own.exists()) {
            try (DataInputStream d = input(own)) {
                String link = d.readUTF();
                PrivateKey sk = KeyFactory.getInstance("EC").generatePrivate(new PKCS8EncodedKeySpec(Identity.decode(d.readUTF())));
                me = Identity.parse(link, sk);
                web = d.readBoolean();
            }
            File[] files = dir.listFiles((a, b) -> b.endsWith(".chat"));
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
        }
        net = transport == null ? null : transport.apply(this);
        log("START contacts=" + peers.size() + " unreadable=" + unreadableFiles.size());
        if (net != null && threaded) {
            net.start();
        }
    }

    // ---- Files --------------------------------------------------------------------------

    static DataInputStream input(File f) throws IOException {
        return new DataInputStream(new BufferedInputStream(new FileInputStream(f)));
    }

    interface Writer {
        void save(DataOutputStream d) throws IOException;
    }

    void write(String file, Writer w) throws IOException {
        File tmp = new File(root, file + ".tmp");
        try (FileOutputStream s = new FileOutputStream(tmp); DataOutputStream d = new DataOutputStream(new BufferedOutputStream(s))) {
            w.save(d);
            d.flush();
            s.getFD().sync();
        }
        Files.move(tmp.toPath(), new File(root, file).toPath(), StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
    }

    void save(Peer p) throws IOException {
        write(p.who.id + ".chat", d -> {
            d.writeUTF(FILE_VERSION);
            d.writeUTF(p.who.link());
            d.writeBoolean(p.contact);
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
            String first = d.readUTF();
            boolean v2 = first.equals(FILE_VERSION);
            Peer p = new Peer(Identity.parse(v2 ? d.readUTF() : first, null), !v2 || d.readBoolean());
            p.ack = d.readInt();
            p.read = d.readInt();
            p.readScheduled = p.read;
            if (!f.getName().equals(p.who.id + ".chat")) {
                throw new IOException("Wrong conversation file");
            }
            int n = d.readInt();
            if (n < 0 || n > f.length() / 15) {
                throw new IOException("Invalid message count");
            }
            for (int i = 0; i < n; i++) {
                boolean own = d.readBoolean();
                int seq = d.readInt();
                long time = d.readLong();
                Content content;
                if (v2) {
                    byte[] bytes = new byte[d.readUnsignedShort()];
                    d.readFully(bytes);
                    content = Content.fromBytes(bytes);
                } else {
                    content = Content.text(d.readUTF());
                }
                Msg m = new Msg(own, seq, time, content);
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

    /** The link to give to a new contact, with our mailbox nodes if we have them. */
    synchronized String link() {
        return me == null ? "" : ContactLink.write(me, mailboxes.announcedNodes());
    }

    /** What to tell the user about the link from link(). */
    synchronized String linkAdvice() {
        String advice = "Отправьте ссылку лично собеседнику. Не публикуйте её.";
        if (!web) {
            return advice;
        }
        return advice + (mailboxes.announcedNodes().isEmpty()
                ? " Почтовых узлов в ссылке пока нет: первое сообщение дойдёт, только когда вы оба в сети."
                : " В ней IP-адреса ваших почтовых узлов. Через несколько дней они могут устареть, тогда отправьте новую ссылку.");
    }

    synchronized void setup(String name, boolean internet) throws Exception {
        if (me != null) {
            throw new IOException("Профиль уже создан");
        }
        profile(Identity.make(name.trim()), internet);
    }

    void profile(Identity i, boolean enabled) throws IOException {
        write("profile", d -> {
            d.writeUTF(i.link());
            d.writeUTF(Identity.b64(i.secret.getEncoded()));
            d.writeBoolean(enabled);
        });
        me = i;
        web = enabled;
        log("INTERNET=" + web);
        if (net != null) {
            net.reset();
        }
    }

    synchronized boolean internet() {
        return web;
    }

    synchronized void internet(boolean enabled) {
        try {
            if (me != null && web != enabled) {
                profile(me, enabled);
            }
        } catch (IOException e) {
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
        ContactLink link = ContactLink.parse(text.trim());
        String id = add(link.who, true);
        mailboxes.learnFromLink(id, link.nodes);
        return id;
    }

    /** Adds a peer; a hidden one (contact false) becomes a contact when the user adds it. */
    synchronized String add(Identity i, boolean contact) throws Exception {
        if (me.id.equals(i.id)) {
            throw new IOException("Это твоя ссылка");
        }
        if (unreadableFiles.contains(i.id + ".chat")) {
            throw new IOException("Conversation needs recovery");
        }
        Peer p = peers.get(i.id);
        if (p == null) {
            p = new Peer(i, contact);
            save(p);
            peers.put(i.id, p);
            log("ADD p" + index(i.id) + (contact ? "" : " hidden"));
        } else if (contact && !p.contact) {
            p.contact = true;
            save(p);
        }
        return i.id;
    }

    /** A contact link or a channel link, as the user pasted it. */
    synchronized String addLink(String link) throws Exception {
        link = link.trim();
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
            if (p.contact) {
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
        return new ArrayList<>(peers.keySet()).indexOf(id) + 1;
    }

    /** Every peer the network talks to, hidden ones included. */
    synchronized String[] ids() {
        return peers.keySet().toArray(new String[0]);
    }

    /** What the list of chats shows: contacts, groups, channels. */
    synchronized String[] conversations() {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.contact) {
                out.add(p.who.id);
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

    /** False for a channel we only follow. */
    synchronized boolean canWrite(String id) {
        return !channels.has(id) || channels.owns(id);
    }

    synchronized String title(String id) {
        Peer p = peers.get(id);
        if (p != null) {
            return p.who.display + " · " + id.substring(0, 6);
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
            return p.state;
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
        log("QUEUE p" + index(p.who.id) + " #" + m.seq);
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
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        DataOutputStream d = new DataOutputStream(buf);
        d.writeUTF(me.link());
        d.writeInt(p.received);
        Content content = null;
        if (seq > 0) {
            Msg m = p.sent.get(seq - 1);
            d.writeInt(m.seq);
            d.writeLong(m.time);
            d.writeUTF(m.text);
            if (m.content.kind != Content.TEXT) {
                content = withData(m.content);
            }
        } else {
            d.writeInt(0);
        }
        d.writeUTF(addresses);
        if (content != null) {
            byte[] bytes = content.toBytes(true);
            d.writeByte(CONTENT_BLOCK);
            d.writeByte(CONTENT_BLOCK_VERSION);
            d.writeShort(bytes.length);
            d.write(bytes);
        }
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

    // MAIL_TAKE if the mailbox may forget the packet: taken now or before, or not for us. MAIL_KEEP if it comes too early.
    synchronized int acceptFromMailbox(byte[] bytes) {
        int seq;
        try {
            if (bytes.length < 140 || !Identity.dest(bytes).equals(me.id)) {
                return MAIL_TAKE;
            }
            DataInputStream d = new DataInputStream(new ByteArrayInputStream(me.open(bytes)));
            d.readUTF();
            d.readInt();
            seq = d.readInt();
        } catch (Exception e) {
            return MAIL_TAKE;
        }
        try {
            String id = accept(bytes, "MAILBOX");
            if (id == null) {
                return MAIL_TAKE;
            }
            return seq <= peers.get(id).received ? MAIL_TAKE : MAIL_KEEP;
        } catch (Exception e) {
            return MAIL_KEEP;
        }
    }

    synchronized String accept(byte[] bytes, String route) throws Exception {
        if (bytes.length < 140 || bytes.length > MAX_PACKET || !Identity.dest(bytes).equals(me.id)) {
            return null;
        }
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(me.open(bytes)));
        String link = d.readUTF();
        if (link.isEmpty()) {
            return relay == null || route.equals("RELAY") ? null : relay.control(d, Identity.source(bytes), Arrays.copyOfRange(bytes, 16, 107));
        }
        Identity from = Identity.parse(link, null);
        if (!Arrays.equals(from.pub, Arrays.copyOfRange(bytes, 16, 107))) {
            return null;
        }
        if (route.equals("RELAY") && !peers.containsKey(from.id)) {
            return null;
        }
        int ack = d.readInt(), seq = d.readInt();
        long t = 0;
        String text = "";
        if (seq > 0) {
            t = d.readLong();
            text = d.readUTF();
            if (text.isEmpty() || text.length() > Content.MAX_TEXT) {
                return null;
            }
        }
        String addresses = d.readUTF();
        if (addresses.length() > 512) {
            return null;
        }
        Content content = readContent(d);
        if (seq > 0 && content == null) {
            content = Content.text(text);
        }
        Peer known = peers.get(from.id);
        // A stranger who writes to us becomes a contact. So does a group member who writes privately.
        boolean writesPrivately = seq > 0 && known != null && seq == known.received + 1 && content.standsAlone();
        String id = add(from, known == null || writesPrivately);
        Peer p = peers.get(id);
        int old = p.ack;
        boolean incoming = seq == p.received + 1;
        if (incoming) {
            receive(p, content, t); // throws if it could not be kept; then we do not acknowledge it
            if (content.kind == Content.MEDIA && !content.isMediaHeader()) {
                content.data = null; // the bytes are in MediaFiles now
            }
        }
        if (ack > old && ack <= p.sent.size()) {
            p.ack = ack;
        }
        if (incoming) {
            p.messages.add(new Msg(false, seq, t, content));
            p.received++;
        }
        if (incoming || p.ack != old) {
            try {
                save(p);
            } catch (IOException e) {
                p.ack = old;
                if (incoming) {
                    p.messages.remove(p.messages.size() - 1);
                    p.received--;
                }
                throw e;
            }
            changed(id);
            for (int i = old; i < p.ack; i++) {
                if (p.sent.get(i).content.kind == Content.GROUP_POST) {
                    changed(p.sent.get(i).content.group); // it shows how many members have the post
                }
            }
            if (incoming) {
                log("RX p" + index(id) + " #" + seq + " " + route);
            }
            if (p.ack != old) {
                log("ACK p" + index(id) + " #" + p.ack + " " + route);
            }
            if (net != null) {
                net.talked(id);
            }
        }
        if (d.available() > 0) {
            try {
                mailboxes.learn(d, from, !route.equals("MAILBOX"));
            } catch (Exception e) {
                log("MAILBOX_HINT_ERROR");
            }
        }
        if (relay != null && !route.equals("RELAY") && d.available() > 0) {
            try {
                relay.learn(d, from);
            } catch (Exception e) {
                log("RELAY_HINT_ERROR");
            }
        }
        if (net != null) {
            net.seen(id, addresses, route, seq > 0);
        }
        return id;
    }

    /** The 'C' block, if the packet has one. Content we cannot read is kept as UNKNOWN, so the stream goes on. */
    private static Content readContent(DataInputStream d) throws IOException {
        d.mark(2);
        if (d.read() != CONTENT_BLOCK) {
            d.reset();
            return null;
        }
        int version = d.readUnsignedByte();
        byte[] bytes = new byte[d.readUnsignedShort()];
        d.readFully(bytes);
        if (version != CONTENT_BLOCK_VERSION) {
            return Content.unreadable(bytes);
        }
        try {
            return Content.fromBytes(bytes);
        } catch (IOException e) {
            return Content.unreadable(bytes);
        }
    }

    /** What a new item from a peer changes besides the peer's own stream. */
    private void receive(Peer p, Content c, long time) throws Exception {
        if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
            media.write(p.who.id, c);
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
            if (p == null) {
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
        try (FileOutputStream f = new FileOutputStream(new File(root, "events.txt"))) {
            f.write(Identity.utf(trace.toString()));
        } catch (IOException ignored) {
            // The log is best effort.
        }
    }

    synchronized String logs() {
        return "Mesh Direct / 06 · UTC epoch ms · " + type + "\n" + trace;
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
            return new ArrayList<>(peers.keySet());
        }

        public List<Mailboxes.Unacknowledged> unacknowledged(String friend) {
            Peer p = peers.get(friend);
            List<Mailboxes.Unacknowledged> out = new ArrayList<>();
            for (int i = p.ack; i < p.sent.size(); i++) {
                Msg m = p.sent.get(i);
                out.add(new Mailboxes.Unacknowledged(m.seq, m.time));
            }
            return out;
        }

        public int acknowledgement(String friend) {
            return peers.get(friend).received;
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
