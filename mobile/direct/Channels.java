package mesh.direct;

import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.security.KeyFactory;
import java.security.PrivateKey;
import java.security.spec.PKCS8EncodedKeySpec;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;
import mesh.core.Identity;
import mesh.core.Mailboxes;
import mesh.core.OverlayPacket;

/**
 * Channels: one author, up to Settings.channelMaxSubscribers readers. How it
 * works and what it costs is in CHANNELS.md.
 *
 * In short: a channel has its own key. The author signs each post and puts
 * it on the author's own mailbox nodes, which serve as channel nodes.
 * Subscribers ask a channel node for posts after the last one they have,
 * at the time they greet their own mailbox nodes anyway. A channel node
 * counts subscribers and refuses new ones above the limit. Subscribers ask
 * under a random key made for this one channel, so nodes do not learn who
 * they are, only their IP.
 *
 * Posts are public: anyone with the link reads them, and channel nodes can
 * read them too. They are signed, so nobody can forge or change one.
 *
 * Every method runs under Chat's lock, on the Net thread or a screen's.
 */
final class Channels implements Mailboxes.Extension {
    static final String LINK_PREFIX = "mesh://channel/1/";
    private static final String FILE_PREFIX = "channel-";
    private static final String HOSTED_FILE = "channels-hosted-v1";

    // Types of frames, see OverlayPacket.
    static final int POST = 11; // a post, signed by the channel key
    static final int NODES = 12; // the channel's title and nodes, signed by the channel key
    static final int PUT = 13; // the author puts posts and nodes on its mailbox node
    static final int HELD = 14; // the node has the channel up to this post
    static final int GET = 15; // a subscriber asks for posts after a number
    static final int POSTS = 16; // posts, nodes and reaction counts
    static final int REACT = 17; // a subscriber reacts to a post
    private static final int OK = 0, UNKNOWN = 1, FULL = 2; // answers to GET

    private static final long SAVE_MS = 5_000;
    static final int MAX_EMOJI_KINDS = 8; // different reactions counted per post; more would let reactions fill the answer

    static final class Post {
        final int number;
        final long time;
        final Content content;

        Post(int number, long time, Content content) {
            this.number = number;
            this.time = time;
            this.content = content;
        }
    }

    static final class Channel {
        final String id;
        Identity key; // the channel key; only the author has it
        String title = "Канал";
        List<Mailboxes.Box> nodes = new ArrayList<>();
        int nodesVersion;
        Identity pseudonym; // who we are to channel nodes
        final List<Post> posts = new ArrayList<>();
        int read; // posts we have seen
        final Map<Integer, Map<String, Integer>> counts = new TreeMap<>(); // post -> emoji -> count, from nodes
        final Map<Integer, String> mine = new TreeMap<>(); // our reactions
        int subscribers = -1; // as a node last told us; -1 if none did
        String problem = ""; // shown in the status line
        long lastPoll = Long.MIN_VALUE / 2, lastAskAll = Long.MIN_VALUE / 2, lastAnswer; // monotonic
        // The author's progress per node: what it holds, and when to try again.
        final Map<String, Integer> heldPosts = new HashMap<>(), heldNodes = new HashMap<>();
        final Map<String, Long> nextPut = new HashMap<>();
        final Map<String, Integer> putAttempts = new HashMap<>();

        Channel(String id) {
            this.id = id;
        }

        boolean owned() {
            return key != null;
        }

        int highest() {
            return posts.isEmpty() ? 0 : posts.get(posts.size() - 1).number;
        }
    }

    private final Chat chat;
    private final Mailboxes mailboxes;
    private final ChatSettings settings;
    private final ChannelStore hosted;
    private final Map<String, Channel> all = new LinkedHashMap<>();
    private final Random random = new Random();
    private String onScreen = ""; // the channel the user is looking at; it is polled often
    private boolean hostedDirty;
    private long hostedSaved;
    private long lastExpire = Long.MIN_VALUE / 2;

    Channels(Chat chat, Mailboxes mailboxes, ChatSettings settings) {
        this.chat = chat;
        this.mailboxes = mailboxes;
        this.settings = settings;
        this.hosted = new ChannelStore(settings);
        mailboxes.extend(this);
    }

    // ---- What the screens ask -------------------------------------------------------------

    List<String> ids() {
        return new ArrayList<>(all.keySet());
    }

    boolean has(String id) {
        return all.containsKey(id);
    }

    boolean owns(String id) {
        Channel c = all.get(id);
        return c != null && c.owned();
    }

    String title(String id) {
        return all.get(id).title;
    }

    String status(String id) {
        Channel c = all.get(id);
        if (!c.problem.isEmpty()) {
            return c.problem;
        }
        if (c.nodes.isEmpty()) {
            return c.owned() ? "Канал · ждём почтовые узлы, без них подписчики его не видят" : "Канал · нет узлов";
        }
        // The author asks nodes for reaction counts too, so it counts itself.
        int readers = c.owned() ? c.subscribers - 1 : c.subscribers;
        String count = readers >= 0 ? " · подписчиков: " + readers : "";
        String fresh = c.lastAnswer == 0 ? " · ещё не обновлялся" : "";
        return "Канал" + count + fresh;
    }

    int unread(String id) {
        Channel c = all.get(id);
        int n = 0;
        for (int i = c.read; i < c.posts.size(); i++) {
            if (c.posts.get(i).content.standsAlone()) {
                n++;
            }
        }
        return n;
    }

    void read(String id) {
        Channel c = all.get(id);
        if (c.read < c.posts.size()) {
            c.read = c.posts.size();
            save(c);
        }
    }

    /** The user opened this channel, or "" when they left it. */
    void viewing(String id) {
        if (!id.equals(onScreen) && all.containsKey(id)) {
            all.get(id).lastPoll = Long.MIN_VALUE / 2; // fresh posts now
        }
        onScreen = id;
    }

    List<Chat.Entry> entries(String id) {
        Channel c = all.get(id);
        List<Chat.Entry> out = new ArrayList<>();
        for (Post p : c.posts) {
            if (!p.content.standsAlone()) {
                continue;
            }
            Chat.Entry e = chat.entry(p.content, c.id, p.time);
            e.own = c.owned();
            e.author = c.title;
            e.ref = new Content.Ref(c.id, c.id, p.number);
            Map<String, Integer> counts = c.counts.get(p.number);
            e.reactions = counts == null ? "" : Chat.Reactions.format(counts);
            e.myReaction = c.mine.containsKey(p.number) ? c.mine.get(p.number) : "";
            out.add(e);
        }
        return out;
    }

    /** The link to give subscribers, or null while the channel has no nodes. */
    String link(String id) throws IOException {
        Channel c = all.get(id);
        if (!c.owned() || c.nodes.isEmpty()) {
            return null; // a subscriber forwards the link it got
        }
        ByteArrayOutputStream nodes = new ByteArrayOutputStream();
        Mailboxes.writeBoxes(new DataOutputStream(nodes), c.nodes);
        return LINK_PREFIX + Identity.b64(c.key.pub) + "." + Identity.b64(Identity.utf(c.title)) + "." + Identity.b64(nodes.toByteArray());
    }

    // ---- What the user does --------------------------------------------------------------------

    String create(String title) throws Exception {
        title = title.trim();
        if (title.isEmpty() || title.length() > Content.MAX_TITLE) {
            throw new IOException("Название канала от 1 до " + Content.MAX_TITLE + " символов");
        }
        Identity key = Identity.make("channel");
        Channel c = new Channel(key.id);
        c.key = key;
        c.title = title;
        c.pseudonym = Identity.make("-");
        all.put(c.id, c);
        save(c);
        chat.node.log("CHANNEL_CREATE");
        return c.id;
    }

    String follow(String link) throws Exception {
        String[] fields;
        byte[] pub;
        String title;
        List<Mailboxes.Box> nodes;
        try {
            if (!link.startsWith(LINK_PREFIX) || link.length() > 2000) {
                throw new IOException();
            }
            fields = link.substring(LINK_PREFIX.length()).split("\\.", -1);
            pub = Identity.decode(fields[0]);
            title = new String(Identity.decode(fields[1]), "UTF-8");
            nodes = Mailboxes.readBoxes(new DataInputStream(new java.io.ByteArrayInputStream(Identity.decode(fields[2]))));
            if (fields.length != 3 || pub.length != 91 || title.isEmpty() || title.length() > Content.MAX_TITLE) {
                throw new IOException();
            }
        } catch (Exception e) {
            throw new IOException("Скопируй ссылку mesh://channel/ целиком");
        }
        String id = Identity.b64(java.util.Arrays.copyOf(Identity.hash(pub), 16));
        Channel c = all.get(id);
        if (c != null) {
            return id;
        }
        c = new Channel(id);
        c.title = title;
        c.nodes = nodes;
        c.pseudonym = Identity.make("-");
        all.put(id, c);
        save(c);
        chat.node.log("CHANNEL_FOLLOW " + nodes.size());
        return id;
    }

    void unfollow(String id) {
        Channel c = all.remove(id);
        if (c != null) {
            chat.files.file(FILE_PREFIX + id).delete();
        }
    }

    /** A post in our own channel. */
    void post(String id, Content content) throws Exception {
        Channel c = all.get(id);
        if (c == null || !c.owned()) {
            throw new IOException("Писать в канал может только его автор");
        }
        if (!content.standsAlone() && content.kind != Content.MEDIA) {
            throw new IOException("В канал можно писать текст и картинки");
        }
        c.posts.add(new Post(c.highest() + 1, chat.node.timestamp(), content));
        c.read = c.posts.size();
        c.nextPut.clear(); // push now
        save(c);
        chat.changed(id);
    }

    void react(String id, int number, String emoji) throws Exception {
        Channel c = all.get(id);
        String old = c.mine.containsKey(number) ? c.mine.get(number) : "";
        if (old.equals(emoji)) {
            return;
        }
        if (emoji.isEmpty()) {
            c.mine.remove(number);
        } else {
            c.mine.put(number, emoji);
        }
        Map<String, Integer> counts = c.counts.get(number); // show it at once; nodes will send the real count
        if (counts == null) {
            counts = new LinkedHashMap<>();
            c.counts.put(number, counts);
        }
        if (!old.isEmpty()) {
            counts.merge(old, -1, Integer::sum);
            counts.values().removeIf(n -> n <= 0);
        }
        if (!emoji.isEmpty()) {
            counts.merge(emoji, 1, Integer::sum);
        }
        save(c);
        chat.changed(id);
        if (mailboxes.running()) {
            for (Mailboxes.Box node : c.nodes) {
                send(node, react(c, number, emoji));
            }
        }
    }

    // ---- Timers ----------------------------------------------------------------------------------

    /** While the Internet mode is on. */
    @Override
    public void tick(long now) throws Exception {
        for (Channel c : all.values()) {
            try {
                if (c.owned()) {
                    updateNodes(c);
                    push(c, now);
                }
                poll(c, now);
            } catch (Exception e) {
                chat.node.log("CHANNEL_ERROR " + e.getClass().getSimpleName()); // one channel must not stop the others or the network
            }
        }
        if (now - lastExpire > 60_000) {
            lastExpire = now;
            hostedDirty |= hosted.expire(mailboxes.wall());
        }
        if (hostedDirty && now - hostedSaved > SAVE_MS) {
            saveHosted();
            hostedSaved = now;
        }
    }

    /** The author's channel nodes are its mailbox nodes; subscribers learn a new list from any node. */
    private void updateNodes(Channel c) {
        List<Mailboxes.Box> now = mailboxes.announcedNodes();
        if (now.isEmpty() || sameNodes(now, c.nodes)) {
            return;
        }
        c.nodes = now;
        c.nodesVersion++;
        c.nextPut.clear();
        save(c);
        chat.node.log("CHANNEL_NODES " + now.size());
    }

    /** Gives every channel node the latest node list and the posts it lacks. */
    private void push(Channel c, long now) throws Exception {
        for (Mailboxes.Box node : c.nodes) {
            int heldPosts = c.heldPosts.containsKey(node.name) ? c.heldPosts.get(node.name) : 0;
            int heldNodes = c.heldNodes.containsKey(node.name) ? c.heldNodes.get(node.name) : 0;
            Long next = c.nextPut.get(node.name);
            if ((heldPosts >= c.highest() && heldNodes >= c.nodesVersion) || (next != null && now < next)) {
                continue;
            }
            int attempts = c.putAttempts.containsKey(node.name) ? c.putAttempts.get(node.name) + 1 : 1;
            c.putAttempts.put(node.name, attempts);
            c.nextPut.put(node.name, now + Math.min(settings.firstRetryMs << Math.min(attempts - 1, 20), settings.longestRetryMs));
            // A node that has nothing gets the latest posts it would keep, not the whole history.
            int from = Math.max(heldPosts, c.highest() - settings.channelPosts);
            List<byte[]> inner = new ArrayList<>();
            inner.add(signedNodes(c));
            int size = inner.get(0).length;
            for (Post p : c.posts) {
                if (p.number <= from) {
                    continue;
                }
                byte[] signed = signedPost(c, p);
                if (size + signed.length > settings.channelReplyBytes) {
                    break;
                }
                inner.add(signed);
                size += signed.length;
            }
            send(node, OverlayPacket.make(chat.me(), PUT, mailboxes.wall(), out -> {
                out.writeShort(inner.size());
                for (byte[] packet : inner) {
                    out.writeShort(packet.length);
                    out.write(packet);
                }
            }));
        }
    }

    /**
     * Asks for new posts. In the background we ask when we greet our mailbox
     * nodes, so the radio wakes once for both; on screen, every few seconds.
     * Once a day we ask every node, so that each counts us and has our
     * reactions; otherwise one node at random.
     */
    private void poll(Channel c, long now) throws Exception {
        if (c.nodes.isEmpty()) {
            return;
        }
        boolean shown = c.id.equals(onScreen);
        long interval = shown ? settings.channelPollOpenMs : settings.channelPollMs;
        boolean withGreeting = mailboxes.greetedWithin(5_000);
        if (now - c.lastPoll < interval || (!shown && !withGreeting && now - c.lastPoll < 2 * interval)) {
            return;
        }
        c.lastPoll = now;
        if (now - c.lastAskAll >= settings.channelJoinAllMs) {
            c.lastAskAll = now;
            for (Mailboxes.Box node : c.nodes) {
                send(node, get(c));
                for (Map.Entry<Integer, String> r : c.mine.entrySet()) {
                    if (r.getKey() > c.highest() - settings.channelPosts) {
                        send(node, react(c, r.getKey(), r.getValue()));
                    }
                }
            }
        } else {
            send(c.nodes.get(random.nextInt(c.nodes.size())), get(c));
        }
    }

    // ---- Frames ------------------------------------------------------------------------------------

    @Override
    public void handle(OverlayPacket p, String from, DataInputStream in, Mailboxes.Reply reply) throws Exception {
        switch (p.type) {
            case PUT:
                onPut(from, in, reply);
                break;
            case HELD:
                onHeld(from, in);
                break;
            case GET:
                onGet(from, in, reply);
                break;
            case POSTS:
                onPosts(from, in);
                break;
            case REACT:
                onReact(from, in);
                break;
            default:
                break; // a newer version
        }
    }

    /** As a node: the author puts its channel here. Only our own mailbox clients may, so strangers cannot use our disk. */
    private void onPut(String author, DataInputStream in, Mailboxes.Reply reply) throws Exception {
        if (!mailboxes.serves(author) && !author.equals(chat.me().id)) {
            return;
        }
        int n = in.readUnsignedShort();
        String channel = null;
        for (int i = 0; i < n; i++) {
            byte[] raw = new byte[in.readUnsignedShort()];
            in.readFully(raw);
            OverlayPacket inner = OverlayPacket.parse(raw);
            if (inner == null || (inner.type != POST && inner.type != NODES)) {
                return;
            }
            String id = Identity.b64(inner.senderId);
            if (channel != null && !channel.equals(id)) {
                return; // one channel per PUT
            }
            channel = id;
            if (!hosted.put(id, author, inner, raw, mailboxes.wall())) {
                return;
            }
        }
        if (channel == null) {
            return;
        }
        hostedDirty = true;
        ChannelStore.Hosted h = hosted.byId.get(channel);
        String id = channel;
        int subscribers = h.subscriberCount(mailboxes.wall(), settings.channelSubscriberTtlMs);
        reply.send(OverlayPacket.make(chat.me(), HELD, mailboxes.wall(), out -> {
            out.write(Identity.decode(id));
            out.writeInt(h.highest());
            out.writeInt(h.nodesVersion);
            out.writeInt(subscribers);
        }));
    }

    /** As the author: a node tells us what it has. */
    private void onHeld(String node, DataInputStream in) throws Exception {
        byte[] id = new byte[16];
        in.readFully(id);
        Channel c = all.get(Identity.b64(id));
        if (c == null || !c.owned()) {
            return;
        }
        c.heldPosts.put(node, in.readInt());
        c.heldNodes.put(node, in.readInt());
        c.putAttempts.remove(node);
        c.nextPut.remove(node);
        int subscribers = in.readInt();
        if (subscribers != c.subscribers) {
            c.subscribers = subscribers;
            chat.changed(c.id);
        }
    }

    /** As a node: a subscriber asks for posts. */
    private void onGet(String pseudonym, DataInputStream in, Mailboxes.Reply reply) throws Exception {
        byte[] idBytes = new byte[16];
        in.readFully(idBytes);
        int after = in.readInt();
        String id = Identity.b64(idBytes);
        ChannelStore.Hosted h = hosted.byId.get(id);
        long wall = mailboxes.wall();
        int status = OK;
        if (h == null) {
            status = UNKNOWN;
        } else {
            Long last = h.lastGet.get(pseudonym);
            if (last != null && mailboxes.now() - last < settings.channelGetGapMs) {
                return; // too often
            }
            h.lastGet.put(pseudonym, mailboxes.now());
            if (!h.subscribers.containsKey(pseudonym)
                    && h.subscriberCount(wall, settings.channelSubscriberTtlMs) >= settings.channelMaxSubscribers) {
                status = FULL;
            } else {
                h.subscribers.put(pseudonym, wall);
                hostedDirty = true;
            }
        }
        int answer = status;
        List<byte[]> posts = answer == OK ? hosted.postsAfter(h, after, settings.channelReplyBytes) : new ArrayList<byte[]>();
        Map<Integer, Map<String, Integer>> counts = answer == OK ? hosted.counts(h) : new TreeMap<Integer, Map<String, Integer>>();
        int subscribers = h == null ? 0 : h.subscriberCount(wall, settings.channelSubscriberTtlMs);
        reply.send(OverlayPacket.make(chat.me(), POSTS, wall, out -> {
            out.write(idBytes);
            out.writeByte(answer);
            out.writeInt(subscribers);
            byte[] nodes = h == null ? new byte[0] : h.nodes;
            out.writeShort(nodes.length);
            out.write(nodes);
            out.writeShort(posts.size());
            for (byte[] post : posts) {
                out.writeShort(post.length);
                out.write(post);
            }
            out.writeShort(counts.size());
            for (Map.Entry<Integer, Map<String, Integer>> e : counts.entrySet()) {
                out.writeInt(e.getKey());
                out.writeByte(Math.min(e.getValue().size(), 255));
                int k = 0;
                for (Map.Entry<String, Integer> emoji : e.getValue().entrySet()) {
                    if (k++ == 255) {
                        break;
                    }
                    out.writeUTF(emoji.getKey());
                    out.writeInt(emoji.getValue());
                }
            }
        }));
    }

    /** As a subscriber: posts from a node. We check every signature against the channel id. */
    private void onPosts(String node, DataInputStream in) throws Exception {
        byte[] idBytes = new byte[16];
        in.readFully(idBytes);
        Channel c = all.get(Identity.b64(idBytes));
        if (c == null || !isNode(c, node)) {
            return; // only the channel's nodes may tell us about it
        }
        int status = in.readUnsignedByte();
        int subscribers = in.readInt();
        c.lastAnswer = mailboxes.now();
        if (status == FULL) {
            c.problem = "Канал заполнен: в нём уже " + settings.channelMaxSubscribers + " подписчиков";
            chat.changed(c.id);
            return;
        }
        if (status == UNKNOWN) {
            return; // this node lost the channel; others may have it
        }
        c.problem = "";
        c.subscribers = subscribers;
        byte[] nodes = new byte[in.readUnsignedShort()];
        in.readFully(nodes);
        OverlayPacket list = nodes.length == 0 ? null : OverlayPacket.parse(nodes);
        if (list != null && list.type == NODES && c.id.equals(Identity.b64(list.senderId))) {
            DataInputStream d = list.read();
            String title = d.readUTF();
            int version = d.readInt();
            List<Mailboxes.Box> boxes = Mailboxes.readBoxes(d);
            if (version > c.nodesVersion && !c.owned() && !boxes.isEmpty()) {
                c.nodesVersion = version;
                c.nodes = boxes;
                c.title = title;
            }
        }
        int n = in.readUnsignedShort();
        int added = 0;
        for (int i = 0; i < n; i++) {
            byte[] raw = new byte[in.readUnsignedShort()];
            in.readFully(raw);
            OverlayPacket post = OverlayPacket.parse(raw);
            if (post == null || post.type != POST || !c.id.equals(Identity.b64(post.senderId))) {
                continue;
            }
            DataInputStream d = post.read();
            int number = d.readInt();
            byte[] bytes = new byte[d.readUnsignedShort()];
            d.readFully(bytes);
            if (number <= c.highest() || c.owned()) {
                continue;
            }
            Content content;
            try {
                content = Content.fromBytes(bytes);
            } catch (IOException e) {
                content = Content.unreadable(bytes); // signed by the channel, so it is the author's; skip it, do not stall
            }
            if (content.kind == Content.MEDIA && !content.isMediaHeader()) {
                chat.media.write(c.id, content);
                content.data = null;
            }
            c.posts.add(new Post(number, post.time, content));
            added++;
        }
        int reacted = in.readUnsignedShort();
        for (int i = 0; i < reacted; i++) {
            int number = in.readInt();
            int k = in.readUnsignedByte();
            Map<String, Integer> counts = new LinkedHashMap<>();
            for (int j = 0; j < k; j++) {
                counts.put(in.readUTF(), in.readInt());
            }
            if (hasPost(c, number) && counts.size() <= MAX_EMOJI_KINDS) {
                c.counts.put(number, counts);
            }
        }
        if (added > 0) {
            c.lastPoll = Long.MIN_VALUE / 2; // there may be more
            chat.node.log("CHANNEL_POSTS " + added);
        }
        save(c);
        chat.changed(c.id);
    }

    private void onReact(String pseudonym, DataInputStream in) throws Exception {
        byte[] idBytes = new byte[16];
        in.readFully(idBytes);
        int number = in.readInt();
        String emoji = in.readUTF();
        ChannelStore.Hosted h = hosted.byId.get(Identity.b64(idBytes));
        if (h != null && h.subscribers.containsKey(pseudonym) && emoji.length() <= Content.MAX_EMOJI) {
            hosted.react(h, pseudonym, number, emoji);
            hostedDirty = true;
        }
    }

    // ---- Helpers -------------------------------------------------------------------------------------

    private byte[] get(Channel c) throws Exception {
        int after = c.owned() ? Integer.MAX_VALUE - 1 : c.highest(); // the author asks only for counts
        return OverlayPacket.make(c.pseudonym, GET, mailboxes.wall(), out -> {
            out.write(Identity.decode(c.id));
            out.writeInt(after);
        });
    }

    private byte[] react(Channel c, int number, String emoji) throws Exception {
        return OverlayPacket.make(c.pseudonym, REACT, mailboxes.wall(), out -> {
            out.write(Identity.decode(c.id));
            out.writeInt(number);
            out.writeUTF(emoji);
        });
    }

    private byte[] signedPost(Channel c, Post p) throws Exception {
        Content content = p.content;
        if (content.kind == Content.MEDIA && !content.isMediaHeader()) {
            try {
                content = chat.media.withData(c.id, content);
            } catch (IOException e) {
                chat.node.log("MEDIA_MISSING"); // zeros, so the channel goes on
                content = Content.mediaData(p.content.mediaId, p.content.offset, p.content.length);
                content.data = new byte[p.content.length];
            }
        }
        byte[] bytes = content.toBytes(true);
        return OverlayPacket.make(c.key, POST, p.time, out -> {
            out.writeInt(p.number);
            out.writeShort(bytes.length);
            out.write(bytes);
        });
    }

    private byte[] signedNodes(Channel c) throws Exception {
        return OverlayPacket.make(c.key, NODES, mailboxes.wall(), out -> {
            out.writeUTF(c.title);
            out.writeInt(c.nodesVersion);
            Mailboxes.writeBoxes(out, c.nodes);
        });
    }

    /** To a node over TCP, or straight into our own handler if the node is this device. */
    private void send(Mailboxes.Box node, byte[] frame) {
        if (node.name.equals(chat.me().id)) {
            OverlayPacket p = OverlayPacket.parse(frame);
            try {
                handle(p, Identity.b64(p.senderId), p.read(), this::local);
            } catch (Exception e) {
                chat.node.log("CHANNEL_ERROR " + e.getClass().getSimpleName());
            }
        } else if (node.address() != null) {
            mailboxes.request(node.address(), frame);
        }
    }

    /** An answer from ourselves as a node. */
    private void local(byte[] frame) {
        OverlayPacket p = OverlayPacket.parse(frame);
        try {
            handle(p, Identity.b64(p.senderId), p.read(), f -> { });
        } catch (Exception e) {
            chat.node.log("CHANNEL_ERROR " + e.getClass().getSimpleName());
        }
    }

    private boolean isNode(Channel c, String node) {
        for (Mailboxes.Box b : c.nodes) {
            if (b.name.equals(node)) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasPost(Channel c, int number) {
        for (int i = c.posts.size() - 1; i >= 0; i--) {
            if (c.posts.get(i).number == number) {
                return true;
            }
            if (c.posts.get(i).number < number) {
                return false;
            }
        }
        return false;
    }

    private static boolean sameNodes(List<Mailboxes.Box> a, List<Mailboxes.Box> b) {
        if (a.size() != b.size()) {
            return false;
        }
        for (int i = 0; i < a.size(); i++) {
            if (!a.get(i).name.equals(b.get(i).name) || !a.get(i).address().equals(b.get(i).address())) {
                return false;
            }
        }
        return true;
    }

    // ---- On disk ------------------------------------------------------------------------------------

    private void save(Channel c) {
        try {
            chat.files.write(FILE_PREFIX + c.id, out -> {
                out.writeUTF(c.id);
                out.writeBoolean(c.owned());
                if (c.owned()) {
                    out.writeUTF(c.key.card());
                    out.writeUTF(Identity.b64(c.key.secret.getEncoded()));
                }
                out.writeUTF(c.pseudonym.card());
                out.writeUTF(Identity.b64(c.pseudonym.secret.getEncoded()));
                out.writeUTF(c.title);
                out.writeInt(c.nodesVersion);
                Mailboxes.writeBoxes(out, c.nodes);
                out.writeInt(c.read);
                out.writeInt(c.subscribers);
                out.writeInt(c.posts.size());
                for (Post p : c.posts) {
                    out.writeInt(p.number);
                    out.writeLong(p.time);
                    byte[] content = p.content.toBytes(false);
                    out.writeShort(content.length);
                    out.write(content);
                }
                out.writeInt(c.mine.size());
                for (Map.Entry<Integer, String> r : c.mine.entrySet()) {
                    out.writeInt(r.getKey());
                    out.writeUTF(r.getValue());
                }
            });
        } catch (IOException e) {
            chat.node.log("CHANNEL_WRITE_ERROR");
        }
    }

    private void saveHosted() {
        try {
            chat.files.write(HOSTED_FILE, hosted::save);
            hostedDirty = false;
        } catch (IOException e) {
            chat.node.log("CHANNEL_WRITE_ERROR");
        }
    }

    void load() throws IOException {
        for (String name : chat.files.names(FILE_PREFIX, "")) {
            try (DataInputStream in = chat.files.read(name)) {
                Channel c = new Channel(in.readUTF());
                if (in.readBoolean()) {
                    c.key = identity(in.readUTF(), in.readUTF());
                }
                c.pseudonym = identity(in.readUTF(), in.readUTF());
                c.title = in.readUTF();
                c.nodesVersion = in.readInt();
                c.nodes = Mailboxes.readBoxes(in);
                c.read = in.readInt();
                c.subscribers = in.readInt();
                int posts = in.readInt();
                for (int i = 0; i < posts; i++) {
                    int number = in.readInt();
                    long time = in.readLong();
                    byte[] content = new byte[in.readUnsignedShort()];
                    in.readFully(content);
                    c.posts.add(new Post(number, time, Content.fromBytes(content)));
                }
                int mine = in.readInt();
                for (int i = 0; i < mine; i++) {
                    c.mine.put(in.readInt(), in.readUTF());
                }
                if (in.read() != -1 || !name.equals(FILE_PREFIX + c.id)) {
                    throw new IOException("Bad channel file");
                }
                all.put(c.id, c);
            } catch (Exception e) {
                chat.files.markUnreadable(name);
            }
        }
        if (chat.files.has(HOSTED_FILE)) {
            try (DataInputStream in = chat.files.read(HOSTED_FILE)) {
                hosted.load(in);
            } catch (Exception e) {
                chat.node.log("CHANNEL_LOAD_ERROR");
            }
        }
    }

    private static Identity identity(String card, String secret) throws Exception {
        PrivateKey sk = KeyFactory.getInstance("EC").generatePrivate(new PKCS8EncodedKeySpec(Identity.decode(secret)));
        return Identity.fromCard(card, sk);
    }
}
