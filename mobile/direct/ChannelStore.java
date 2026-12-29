package mesh.direct;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import mesh.core.OverlayPacket;

/**
 * Channels this device hosts as a mailbox node of their author: the posts
 * and member list the author signed, who reads, and their reactions.
 *
 * We never sign anything here and cannot forge a post: every post and node
 * list is signed by the channel key, and subscribers check that. What a
 * hosting node can do is withhold posts; subscribers ask other nodes too.
 */
final class ChannelStore {

    static final class Hosted {
        final String id;
        String author; // the mailbox client who put it here
        byte[] nodes = new byte[0]; // the signed node list
        int nodesVersion;
        final TreeMap<Integer, byte[]> posts = new TreeMap<>(); // number -> signed post
        long bytes;
        long lastPut; // wall clock
        final Map<String, Long> subscribers = new HashMap<>(); // pseudonym -> last seen, wall clock
        final Map<Integer, Map<String, String>> reactions = new TreeMap<>(); // post -> pseudonym -> emoji
        final transient Map<String, Long> lastGet = new HashMap<>(); // pseudonym -> monotonic time

        Hosted(String id) {
            this.id = id;
        }

        int highest() {
            return posts.isEmpty() ? 0 : posts.lastKey();
        }

        /** Subscribers seen within the window. */
        int subscriberCount(long wall, long window) {
            int n = 0;
            for (long seen : subscribers.values()) {
                if (wall - seen < window) {
                    n++;
                }
            }
            return n;
        }
    }

    private final ChatSettings settings;
    final Map<String, Hosted> byId = new LinkedHashMap<>();

    ChannelStore(ChatSettings settings) {
        this.settings = settings;
    }

    /** A post or node list from the author, already checked to be signed by the channel. Returns false if refused. */
    boolean put(String channel, String author, OverlayPacket inner, byte[] raw, long wall) throws IOException {
        Hosted h = byId.get(channel);
        if (h == null) {
            if (byId.size() >= settings.channelsHosted) {
                return false;
            }
            h = new Hosted(channel);
            byId.put(channel, h);
        }
        h.author = author;
        h.lastPut = wall;
        DataInputStream in = inner.read();
        if (inner.type == Channels.NODES) {
            in.readUTF(); // title
            int version = in.readInt();
            if (version > h.nodesVersion) {
                h.nodesVersion = version;
                h.nodes = raw;
            }
            return true;
        }
        int number = in.readInt();
        if (number <= h.highest()) {
            return true; // we have it, or it is older than what we keep
        }
        h.posts.put(number, raw);
        h.bytes += raw.length;
        while (h.posts.size() > settings.channelPosts || h.bytes > settings.channelBytes) {
            Map.Entry<Integer, byte[]> oldest = h.posts.pollFirstEntry();
            h.bytes -= oldest.getValue().length;
            h.reactions.remove(oldest.getKey());
        }
        return true;
    }

    /** Signed posts after `after`, at most `maxBytes` of them. A new subscriber (after 0) gets only recent ones. */
    List<byte[]> postsAfter(Hosted h, int after, int maxBytes) {
        if (after == 0) {
            after = Math.max(0, h.highest() - settings.channelFirstPosts);
        }
        List<byte[]> out = new ArrayList<>();
        int size = 0;
        for (byte[] post : h.posts.tailMap(after, false).values()) {
            if (size + post.length > maxBytes) {
                break;
            }
            out.add(post);
            size += post.length;
        }
        return out;
    }

    /** Reaction counts for the latest posts that have any. */
    Map<Integer, Map<String, Integer>> counts(Hosted h) {
        Map<Integer, Map<String, Integer>> out = new TreeMap<>();
        List<Integer> numbers = new ArrayList<>(h.reactions.keySet());
        for (int i = Math.max(0, numbers.size() - settings.channelReactionPosts); i < numbers.size(); i++) {
            Map<String, Integer> c = new LinkedHashMap<>();
            for (String emoji : h.reactions.get(numbers.get(i)).values()) {
                c.merge(emoji, 1, Integer::sum);
            }
            out.put(numbers.get(i), c);
        }
        return out;
    }

    void react(Hosted h, String pseudonym, int number, String emoji) {
        if (!h.posts.containsKey(number)) {
            return;
        }
        Map<String, String> m = h.reactions.get(number);
        if (m == null) {
            m = new HashMap<>();
            h.reactions.put(number, m);
        }
        if (emoji.isEmpty()) {
            m.remove(pseudonym);
        } else if (m.containsValue(emoji) || new java.util.HashSet<>(m.values()).size() < Channels.MAX_EMOJI_KINDS) {
            m.put(pseudonym, emoji);
        }
    }

    /** Forgets channels the author stopped updating and subscribers who stopped asking. */
    boolean expire(long wall) {
        boolean changed = false;
        for (Iterator<Hosted> it = byId.values().iterator(); it.hasNext(); ) {
            Hosted h = it.next();
            if (wall - h.lastPut > settings.channelTtlMs) {
                it.remove();
                changed = true;
                continue;
            }
            changed |= h.subscribers.values().removeIf(seen -> wall - seen > settings.channelSubscriberTtlMs);
            for (Map<String, String> m : h.reactions.values()) {
                changed |= m.keySet().retainAll(h.subscribers.keySet()); // reactions of those who stopped reading
            }
            if (h.lastGet.size() > 2 * settings.channelMaxSubscribers) {
                h.lastGet.clear(); // only a rate limit; forgetting it is harmless
            }
        }
        return changed;
    }

    // ---- On disk --------------------------------------------------------------------------

    void save(DataOutputStream out) throws IOException {
        out.writeShort(byId.size());
        for (Hosted h : byId.values()) {
            out.writeUTF(h.id);
            out.writeUTF(h.author);
            out.writeInt(h.nodesVersion);
            out.writeInt(h.nodes.length);
            out.write(h.nodes);
            out.writeLong(h.lastPut);
            out.writeInt(h.posts.size());
            for (Map.Entry<Integer, byte[]> post : h.posts.entrySet()) {
                out.writeInt(post.getKey());
                out.writeShort(post.getValue().length);
                out.write(post.getValue());
            }
            out.writeInt(h.subscribers.size());
            for (Map.Entry<String, Long> s : h.subscribers.entrySet()) {
                out.writeUTF(s.getKey());
                out.writeLong(s.getValue());
            }
            out.writeInt(h.reactions.size());
            for (Map.Entry<Integer, Map<String, String>> r : h.reactions.entrySet()) {
                out.writeInt(r.getKey());
                out.writeInt(r.getValue().size());
                for (Map.Entry<String, String> e : r.getValue().entrySet()) {
                    out.writeUTF(e.getKey());
                    out.writeUTF(e.getValue());
                }
            }
        }
    }

    void load(DataInputStream in) throws IOException {
        byId.clear();
        int channels = in.readUnsignedShort();
        for (int i = 0; i < channels; i++) {
            Hosted h = new Hosted(in.readUTF());
            h.author = in.readUTF();
            h.nodesVersion = in.readInt();
            h.nodes = new byte[in.readInt()];
            in.readFully(h.nodes);
            h.lastPut = in.readLong();
            int posts = in.readInt();
            for (int j = 0; j < posts; j++) {
                int number = in.readInt();
                byte[] post = new byte[in.readUnsignedShort()];
                in.readFully(post);
                h.posts.put(number, post);
                h.bytes += post.length;
            }
            int subscribers = in.readInt();
            for (int j = 0; j < subscribers; j++) {
                h.subscribers.put(in.readUTF(), in.readLong());
            }
            int reacted = in.readInt();
            for (int j = 0; j < reacted; j++) {
                int number = in.readInt();
                int n = in.readInt();
                Map<String, String> m = new HashMap<>();
                for (int k = 0; k < n; k++) {
                    m.put(in.readUTF(), in.readUTF());
                }
                h.reactions.put(number, m);
            }
            byId.put(h.id, h);
        }
    }
}
