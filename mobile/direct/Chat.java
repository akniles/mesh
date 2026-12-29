package mesh.direct;

import java.io.DataInputStream;
import java.io.File;
import java.io.IOException;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Date;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import mesh.core.Identity;
import mesh.core.LinkException;
import mesh.core.Net;
import mesh.core.Node;
import mesh.core.ProfileFiles;
import mesh.core.Settings;
import mesh.core.Vault;

/**
 * The messenger: private chats, groups and channels, who may write to us, and
 * what the screens show of all that.
 *
 * Delivery is not here. A Node takes our items to other devices and brings
 * theirs, without knowing what they are. We keep the items of both sides:
 * together they are the history of a chat.
 *
 * Groups (Groups.java) travel as items in private chats. Channels
 * (Channels.java) do not use private chats at all.
 *
 * This object's lock guards all state, the node's too; the network thread and
 * the screens both take it.
 */
final class Chat implements Node.App {
    private static final Pattern LINK = Pattern.compile("mesh://[a-z]+/[A-Za-z0-9/_-]+");
    private static final String CHAT_SUFFIX = ".chat";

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

    /** Someone we have a private chat with, or share a group with. For now a person is one device: DEVICES.md. */
    static final class Peer {
        final Node.Peer device;
        final Identity who;
        Status status;
        boolean invited; // came with a personal invitation
        boolean verified; // the user compared the safety number
        final ArrayList<Msg> messages = new ArrayList<>(), sent = new ArrayList<>();
        int received, read, readScheduled;

        Peer(Node.Peer device, Status status, boolean invited) {
            this.device = device;
            this.who = device.who;
            this.status = status;
            this.invited = invited;
        }

        private void add(Msg m) {
            messages.add(m);
            if (m.own) {
                sent.add(m);
            } else {
                received++;
            }
        }

        private void remove(Msg m) {
            messages.remove(m);
            if (m.own) {
                sent.remove(m);
            } else {
                received--;
            }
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

    final Node node;
    final ProfileFiles files;
    final ChatSettings settings;
    final Map<String, Peer> peers = new LinkedHashMap<>();
    final MediaFiles media;
    final Groups groups;
    final Channels channels;
    private final ExecutorService storage = Executors.newSingleThreadExecutor(r -> {
        Thread t = new Thread(r, "mesh-storage");
        t.setDaemon(true);
        return t;
    });
    private final Map<String, String> transcripts = new HashMap<>();
    private final Map<String, List<Entry>> entries = new HashMap<>();

    Chat(File dir) throws Exception {
        this(dir, true);
    }

    Chat(File dir, boolean online) throws Exception {
        this(dir, online ? Net::new : null, true, null, Vault.UNPROTECTED);
    }

    Chat(File dir, Function<Node, Net> transport, boolean threaded, Consumer<String> diagnostics,
            Vault.KeyProtector protector) throws Exception {
        ChatSettings chosen;
        String mistake = null;
        try {
            chosen = Settings.load(dir, new ChatSettings());
        } catch (IOException e) {
            chosen = new ChatSettings();
            mistake = e.getMessage();
        }
        settings = chosen;
        node = new Node(dir, this, settings, transport, protector, diagnostics);
        files = node.files;
        media = new MediaFiles(files);
        groups = new Groups(this);
        channels = new Channels(this, node.mailboxes, settings);
        if (mistake != null) {
            node.log("SETTINGS_ERROR " + mistake);
        }
        if (me() != null) {
            for (Node.Peer device : node.peers()) {
                try {
                    peers.put(device.who.id, load(device));
                } catch (Exception e) {
                    node.leaveAlone(device);
                }
            }
            groups.load();
            channels.load();
        }
        node.log("VERSION " + BuildInfo.VERSION);
        node.log("START contacts=" + peers.size() + " unreadable=" + files.unreadableCount()
                + " pairs=" + peers.values().stream().filter(p -> p.device.confirmed()).count());
        node.start(threaded);
    }

    synchronized void close() {
        storage.shutdown();
        node.close();
    }

    // ---- Files --------------------------------------------------------------------------

    void save(Peer p) throws IOException {
        files.write(p.who.id + CHAT_SUFFIX, d -> {
            d.writeByte(p.status.ordinal());
            d.writeBoolean(p.invited);
            d.writeBoolean(p.verified);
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

    private Peer load(Node.Peer device) throws Exception {
        String name = device.who.id + CHAT_SUFFIX;
        if (!files.has(name) && device.acknowledged() == 0) { // the app stopped right after the node had met this peer
            return new Peer(device, device.access() == Node.Access.SILENT ? Status.REQUEST : Status.CONTACT, false);
        }
        try (DataInputStream d = files.read(name)) {
            Peer p = new Peer(device, Status.values()[d.readUnsignedByte()], d.readBoolean());
            p.verified = d.readBoolean();
            p.read = d.readInt();
            p.readScheduled = p.read;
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
                p.add(new Msg(own, seq, time, Content.fromBytes(bytes)));
            }
            if (device.acknowledged() > p.sent.size() || p.read < 0 || p.read > p.received || d.read() != -1) {
                throw new IOException("Invalid conversation");
            }
            if (p.status == Status.BLOCKED != (device.access() == Node.Access.BLOCKED)) { // the app stopped between the two files
                p.status = p.status == Status.BLOCKED ? Status.CONTACT : Status.BLOCKED;
            }
            return p;
        }
    }

    // ---- Profile --------------------------------------------------------------------------

    /** Null until setup(). */
    Identity me() {
        return node.me();
    }

    synchronized String name() {
        return me() == null ? "" : me().display;
    }

    synchronized void setup(String name, boolean internet) throws Exception {
        if (!Identity.validName(name.trim())) {
            throw new IOException(Texts.BAD_NAME);
        }
        node.setup(name.trim(), internet);
    }

    synchronized boolean internet() {
        return node.internet();
    }

    synchronized void internet(boolean enabled) {
        node.internet(enabled);
    }

    synchronized String network() {
        return node.network();
    }

    synchronized void network(String type) {
        network(type, null);
    }

    synchronized void network(String type, Object identity) {
        node.network(type, identity);
    }

    /** A link for one person, who becomes a contact at once. */
    synchronized String invitation() throws IOException {
        return node.invitation();
    }

    /** The public link: whoever has it can ask to be a contact. */
    synchronized String link() {
        return me() == null ? "" : node.link();
    }

    /** Whoever has the old public link and is not in our chats yet cannot write to us any more. */
    synchronized void replaceLink() throws IOException {
        node.replaceLink();
    }

    /** What to tell the user about a link from invitation() or link(). */
    synchronized String linkAdvice(boolean personal) {
        String advice = personal ? Texts.invitationAdvice(settings.inviteMs) : Texts.PUBLIC_LINK;
        return !internet() ? advice
                : advice + " " + (node.mailboxes.announcedNodes().isEmpty() ? Texts.NO_NODES_IN_LINK : Texts.NODES_IN_LINK);
    }

    // ---- People -------------------------------------------------------------------------------

    /** A link the user pasted. */
    synchronized String add(String text) throws Exception {
        Node.Peer device;
        try {
            device = node.add(text.trim());
        } catch (LinkException e) {
            throw new IOException(Texts.badLink(e.reason));
        }
        String id = device.who.id;
        if (peers.containsKey(id)) {
            acceptRequest(id);
        } else {
            remember(device, Status.CONTACT, false);
        }
        return id;
    }

    /** The peer with this identity; a new one gets this status. */
    synchronized Peer peer(Identity who, Status status) throws Exception {
        Node.Peer device = node.meet(who);
        Peer p = peers.get(who.id);
        return p != null ? p : remember(device, status, false);
    }

    private Peer remember(Node.Peer device, Status status, boolean invited) throws IOException {
        Peer p = new Peer(device, status, invited);
        peers.put(p.who.id, p); // before saving: the node knows this peer already
        save(p);
        node.log("ADD " + device.label() + (status == Status.CONTACT ? "" : " " + status.name().toLowerCase(Locale.ROOT)));
        return p;
    }

    @Override
    public void came(Node.Peer device, boolean invited) throws Exception {
        if (peers.containsKey(device.who.id)) {
            acceptRequest(device.who.id);
        } else {
            remember(device, invited ? Status.CONTACT : Status.REQUEST, invited);
        }
    }

    @Override
    public void forgotten(Node.Peer device) throws IOException {
        String id = device.who.id;
        files.delete(id + CHAT_SUFFIX);
        peers.remove(id);
        media.forget(id);
        changed(id);
    }

    synchronized boolean isRequest(String id) {
        Peer p = peers.get(id);
        return p != null && p.status == Status.REQUEST;
    }

    synchronized boolean isContact(String id) {
        Peer p = peers.get(id);
        return p != null && p.status == Status.CONTACT;
    }

    synchronized boolean tooManyRequests() {
        return node.strangers().size() >= settings.requestsSuspicious;
    }

    /** The link has leaked: drops everyone who waits for an answer, and makes the link useless. */
    synchronized void rejectAllAndReplaceLink() throws IOException {
        node.rejectStrangersAndReplaceLink();
    }

    /** The user lets a stranger or a group member in. Groups they invited us to appear now. */
    synchronized void acceptRequest(String id) throws Exception {
        Peer p = peers.get(id);
        if (p.status == Status.CONTACT || p.status == Status.BLOCKED) {
            return;
        }
        node.open(p.device); // from now on we answer
        setStatus(p, Status.CONTACT);
        node.log("ACCEPT " + p.device.label());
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
        node.block(p.device);
        setStatus(p, Status.BLOCKED);
        if (!p.invited) {
            replaceLink();
        }
        node.log("BLOCK " + p.device.label());
    }

    synchronized void unblock(String id) throws Exception {
        Peer p = peers.get(id);
        node.unblock(p.device);
        setStatus(p, Status.CONTACT);
        node.log("UNBLOCK " + p.device.label());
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
        return withStatus(Status.BLOCKED);
    }

    /** Contacts the user added, for choosing group members. */
    synchronized List<String> contacts() {
        return withStatus(Status.CONTACT);
    }

    private List<String> withStatus(Status status) {
        List<String> out = new ArrayList<>();
        for (Peer p : peers.values()) {
            if (p.status == status) {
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

    /** Null until the peer has proved that it owns its keys. */
    synchronized String safetyNumber(String id) throws Exception {
        Peer p = peers.get(id);
        return p == null ? null : node.safetyNumber(p.device);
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

    /** What the list of chats shows: requests, contacts, groups, channels. */
    synchronized String[] conversations() {
        List<String> out = new ArrayList<>();
        out.addAll(withStatus(Status.REQUEST));
        out.addAll(withStatus(Status.CONTACT));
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
                    : p.device.unanswered() ? Texts.NO_ANSWER_YET
                    : Texts.route(p.device.route());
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
            node.log("READ_MARK_ERROR");
        }
    }

    private void saveGroupLater(Groups.Group g) {
        if (!storage.isShutdown()) {
            storage.execute(() -> {
                synchronized (this) {
                    try {
                        groups.save(g);
                    } catch (IOException e) {
                        node.log("READ_MARK_ERROR");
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
        String author = channels.has(id) ? id : me().id;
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
        Msg m = new Msg(true, p.sent.size() + 1, node.timestamp(), content);
        p.add(m);
        try {
            save(p);
        } catch (IOException e) {
            p.remove(m);
            throw e;
        }
        changed(p.who.id);
        node.log("QUEUE " + p.device.label() + " #" + m.seq + partMark(content));
    }

    synchronized void enableRelay() throws IOException {
        node.enableRelay();
    }

    // ---- Our items, for the node ----------------------------------------------------------------

    @Override
    public int written(Node.Peer to) {
        return peers.get(to.who.id).sent.size();
    }

    @Override
    public byte[] item(Node.Peer to, int number) throws IOException {
        return withData(peers.get(to.who.id).sent.get(number - 1).content).toBytes(true);
    }

    @Override
    public long writtenAt(Node.Peer to, int number) {
        return peers.get(to.who.id).sent.get(number - 1).time;
    }

    /** Our media part with its bytes read from disk. If the file is gone, zeros: the stream must go on. */
    private Content withData(Content c) {
        try {
            if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
                return media.withData(me().id, c);
            }
            if (c.kind == Content.GROUP_POST && c.inner.kind == Content.MEDIA && !c.inner.isMediaHeader()) {
                return Content.groupPost(c.group, c.number, media.withData(me().id, c.inner));
            }
        } catch (IOException e) {
            node.log("MEDIA_MISSING");
            Content part = c.kind == Content.MEDIA ? c : c.inner;
            Content zeros = Content.mediaData(part.mediaId, part.offset, part.length);
            zeros.data = new byte[part.length];
            return c.kind == Content.MEDIA ? zeros : Content.groupPost(c.group, c.number, zeros);
        }
        return c;
    }

    @Override
    public void acknowledged(Node.Peer by, int before) {
        changed(by.who.id);
        for (Msg m : peers.get(by.who.id).sent.subList(before, by.acknowledged())) {
            if (m.content.kind == Content.GROUP_POST) {
                changed(m.content.group); // it shows how many members have the post
            }
        }
    }

    // ---- What arrives -----------------------------------------------------------------------------

    @Override
    public int received(Node.Peer from) {
        return peers.get(from.who.id).received;
    }

    /** False if a stranger sent too much before the user accepted them: then the rest waits on their side. */
    @Override
    public boolean receive(Node.Peer from, int number, long time, byte[] item, String route) throws Exception {
        String id = from.who.id;
        Peer p = peers.get(id);
        Content content;
        try {
            content = Content.fromBytes(item);
        } catch (IOException e) {
            content = Content.unreadable(item);
        }
        Msg m = new Msg(false, number, time, content);

        Status old = p.status;
        if (old == Status.HIDDEN && (m.isPrivate() || isUnknownGroup(content))) {
            p.status = Status.REQUEST; // a group member turns to us alone
        }
        if (p.status != Status.CONTACT && isUninvited(m) && uninvitedItems(p) >= settings.requestItems) {
            p.status = old;
            return false;
        }
        applyItem(p, content, time); // throws if it could not be kept; then it comes again
        if (content.kind == Content.MEDIA && !content.isMediaHeader()) {
            content.data = null; // the bytes are in MediaFiles now
        }
        p.add(m);
        try {
            save(p);
        } catch (IOException e) {
            p.status = old;
            p.remove(m);
            throw e;
        }
        changed(id);
        node.log("RX " + from.label() + " #" + number + " " + route + partMark(content));
        return true;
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

    /** What a new item from a peer changes besides the peer's own stream. */
    private void applyItem(Peer p, Content c, long time) throws Exception {
        if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
            media.write(p.who.id, c);
        } else if (isUnknownGroup(c) && p.status != Status.CONTACT) {
            node.log("GROUP_INVITE_WAITS"); // acceptRequest() comes back to it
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
                reactions.put(m.content.target, m.own ? me().id : p.who.id, m.content.emoji);
            }
        }
        List<Entry> out = new ArrayList<>();
        for (Msg m : p.messages) {
            if (!m.visible()) {
                continue;
            }
            Entry e = entry(m.content, m.own ? me().id : p.who.id, m.time);
            e.own = m.own;
            e.author = m.own ? "Вы" : p.who.display;
            e.ref = new Content.Ref("", m.own ? me().id : p.who.id, m.seq);
            if (m.own) {
                e.delivery = m.seq <= p.device.acknowledged() ? "доставлено" : "в очереди";
            }
            if (p.status == Status.REQUEST && m.content.isMediaHeader()) {
                e.picture = null; // a stranger decides what comes, but not what we see
                e.note = Texts.HIDDEN_PICTURE;
            }
            reactions.fill(e, me().id);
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
            e.own = post.author.equals(me().id);
            e.author = groups.nameOf(g, post.author);
            e.ref = new Content.Ref(g.id, post.author, post.number);
            if (e.own) {
                e.delivery = groupDelivery(g, post.number);
            }
            reactions.fill(e, me().id);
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
                    if (m.seq <= p.device.acknowledged()) {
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

    /** The field test counts messages, and a picture is one of them, not a hundred. */
    private static String partMark(Content c) {
        return c.isPicturePart() ? " part" : "";
    }

    synchronized String logs() {
        return "Mesh Direct / " + BuildInfo.VERSION + " · UTC epoch ms · " + network() + "\n" + node.logs();
    }
}
