package mesh.direct;

import java.io.DataInputStream;
import java.io.File;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Groups, built on private chats: a group post is an item in our private
 * stream with each member, so it is delivered, acknowledged and left in
 * mailboxes exactly like a private message. That costs one copy per member,
 * which is why groups are limited to Settings.groupMaxMembers.
 *
 * The creator decides who is in the group. The group id is a hash of the
 * creator's id and a random salt, so a member list is accepted only from
 * the creator. The list goes out in parts (a card is up to 350
 * bytes and a packet only 4096) with a version number; a member who leaves
 * tells the creator, who sends a new list. Members who are not our contacts
 * become hidden peers: we talk to them only for the group.
 *
 * Every method runs under Chat's lock.
 */
final class Groups {

    static final class Post {
        final String author;
        final int number;
        final long time;
        final Content content;

        Post(String author, int number, long time, Content content) {
            this.author = author;
            this.number = number;
            this.time = time;
            this.content = content;
        }
    }

    static final class Group {
        final String id;
        byte[] salt = new byte[16];
        String creator = ""; // unknown until its member list arrives
        int version;
        String title = "Группа";
        List<String> members = new ArrayList<>(); // cards (see Identity), creator and us included
        final List<Post> posts = new ArrayList<>();
        int read; // posts we have seen
        int nextNumber = 1; // our next post here
        boolean left;
        // A member list that is still arriving in parts.
        int pendingVersion;
        String pendingTitle = "";
        String[] pending = new String[0];

        Group(String id) {
            this.id = id;
        }

        /** A post can come before the member list: we keep it, but show the group only once the list is here. */
        boolean known() {
            return version > 0;
        }
    }

    private static final String FILE_PREFIX = "group-";
    private static final int MAX_UNKNOWN = 32; // groups we got posts for but no member list yet

    final Map<String, Group> all = new LinkedHashMap<>();
    private final Chat chat;

    Groups(Chat chat) {
        this.chat = chat;
    }

    static String idFor(String creator, byte[] salt) throws Exception {
        return Identity.b64(Arrays.copyOf(Identity.hash(Identity.utf(creator), salt), 16));
    }

    // ---- What the user does ---------------------------------------------------------

    String create(String title, List<String> peerIds) throws Exception {
        if (title.trim().isEmpty() || title.length() > Content.MAX_TITLE) {
            throw new IOException("Название группы от 1 до " + Content.MAX_TITLE + " символов");
        }
        if (peerIds.isEmpty() || peerIds.size() + 1 > chat.settings.groupMaxMembers) {
            throw new IOException("В группе от 2 до " + chat.settings.groupMaxMembers + " участников");
        }
        byte[] salt = Identity.random(16);
        Group g = new Group(idFor(chat.me.id, salt));
        g.salt = salt;
        g.creator = chat.me.id;
        g.title = title.trim();
        g.members.add(chat.me.card());
        for (String id : peerIds) {
            g.members.add(chat.peers.get(id).who.card());
        }
        all.put(g.id, g);
        publish(g, g.members);
        chat.log("GROUP_CREATE " + g.members.size());
        return g.id;
    }

    /** Only the creator changes the member list. Former members get the new list too, so they know. */
    void setMembers(String groupId, List<String> links) throws Exception {
        Group g = all.get(groupId);
        if (!g.creator.equals(chat.me.id) || links.size() > chat.settings.groupMaxMembers) {
            throw new IOException("Состав меняет только создатель группы");
        }
        List<String> everyone = new ArrayList<>(g.members);
        for (String link : links) {
            if (!everyone.contains(link)) {
                everyone.add(link);
            }
        }
        g.members = new ArrayList<>(links);
        if (!g.members.contains(chat.me.card())) {
            g.members.add(0, chat.me.card());
        }
        publish(g, everyone);
    }

    void post(String groupId, Content inner) throws Exception {
        Group g = all.get(groupId);
        if (g == null || g.left || !g.known()) {
            throw new IOException("Вы не в этой группе");
        }
        int number = g.nextNumber++;
        g.posts.add(new Post(chat.me.id, number, chat.timestamp(), inner));
        g.read = g.posts.size();
        save(g);
        Content wrapped = Content.groupPost(g.id, number, inner);
        for (String link : g.members) {
            Chat.Peer p = peer(link);
            if (p != null && p.status != Chat.Status.BLOCKED) {
                chat.enqueue(p, wrapped);
            }
        }
        chat.changed(g.id);
    }

    void leave(String groupId) throws Exception {
        Group g = all.get(groupId);
        if (g.left) {
            return;
        }
        g.left = true;
        save(g);
        Chat.Peer creator = chat.peers.get(g.creator);
        if (creator != null) {
            chat.enqueue(creator, Content.groupLeave(g.id));
        }
        chat.changed(g.id);
    }

    // ---- What arrives -------------------------------------------------------------------

    /** An item from a peer's private stream that belongs to a group. Throws if it could not be saved. */
    void receive(String from, Content c, long time) throws Exception {
        if (chat.unreadableFiles.contains(FILE_PREFIX + c.group)) {
            // The item stays in the private stream, so a version that can read the group file can add it later.
            if (c.kind == Content.GROUP_POST) {
                keepMediaPart(from, c.inner);
            }
            chat.log("GROUP_UNREADABLE");
            return;
        }
        switch (c.kind) {
            case Content.GROUP_STATE:
                receiveState(from, c);
                break;
            case Content.GROUP_POST:
                receivePost(from, c, time);
                break;
            case Content.GROUP_LEAVE:
                Group g = all.get(c.group);
                if (g != null && g.creator.equals(chat.me.id) && isMember(g, from)) {
                    List<String> rest = new ArrayList<>();
                    for (String link : g.members) {
                        if (!idOf(link).equals(from)) {
                            rest.add(link);
                        }
                    }
                    setMembers(g.id, rest);
                }
                break;
            default:
                return;
        }
        chat.changed(c.group);
    }

    private void receiveState(String from, Content c) throws Exception {
        if (!c.group.equals(idFor(from, c.salt))) {
            return; // not from the creator
        }
        Group g = all.get(c.group);
        if (g != null && g.known() && c.version <= g.version) {
            return; // stale
        }
        if (g == null) {
            g = new Group(c.group);
        }
        // Work on copies, so that a failed save leaves the group as it was and the part is not acknowledged.
        int pendingVersion = g.pendingVersion;
        String pendingTitle = g.pendingTitle;
        String[] pending = g.pending;
        if (c.version != pendingVersion || pending.length != c.memberCount) {
            pendingVersion = c.version;
            pendingTitle = c.text;
            pending = new String[c.memberCount];
        } else {
            pending = pending.clone();
        }
        for (int i = 0; i < c.members.size(); i++) {
            pending[c.first + i] = c.members.get(i);
        }
        boolean complete = true;
        for (String link : pending) {
            complete &= link != null;
        }
        Group before = copy(g);
        g.salt = c.salt;
        g.creator = from;
        if (complete) {
            boolean first = !g.known();
            g.version = pendingVersion;
            g.title = pendingTitle.isEmpty() ? "Группа" : pendingTitle;
            g.members = new ArrayList<>(Arrays.asList(pending));
            g.left = !g.members.contains(chat.me.card());
            g.pendingVersion = 0;
            g.pending = new String[0];
            if (first) {
                // Posts that came before the first list, from someone who is not a member after all.
                Group group = g;
                g.posts.removeIf(p -> !p.author.equals(chat.me.id) && !isMember(group, p.author));
            }
        } else {
            g.pendingVersion = pendingVersion;
            g.pendingTitle = pendingTitle;
            g.pending = pending;
        }
        try {
            save(g);
        } catch (IOException e) {
            restore(g, before);
            throw e;
        }
        all.put(g.id, g);
        if (complete) {
            for (String link : g.members) {
                try {
                    peer(link); // so that we can reach every member
                } catch (Exception e) {
                    chat.log("GROUP_MEMBER_ERROR"); // a damaged conversation file; that member is skipped
                }
            }
            chat.log("GROUP_STATE v" + g.version + " " + g.members.size());
        }
    }

    private void receivePost(String from, Content c, long time) throws Exception {
        Group g = all.get(c.group);
        if (g == null) {
            // The member list is on its way from the creator. Keep a few such groups, not any number a stranger invents.
            if (!validNewId(c.group) || unknownCount() >= MAX_UNKNOWN) {
                return;
            }
            g = new Group(c.group);
        }
        if (g.left || (g.known() && !isMember(g, from))) {
            return;
        }
        keepMediaPart(from, c.inner);
        Post post = new Post(from, c.number, time, c.inner);
        g.posts.add(post);
        try {
            save(g);
        } catch (IOException e) {
            g.posts.remove(post);
            throw e;
        }
        all.put(g.id, g);
    }

    private void keepMediaPart(String from, Content c) throws IOException {
        if (c.kind == Content.MEDIA && !c.isMediaHeader()) {
            chat.media.write(from, c);
            c.data = null;
        }
    }

    private boolean validNewId(String id) {
        try {
            return Identity.decode(id).length == 16 && !chat.peers.containsKey(id) && !chat.channels.has(id);
        } catch (IllegalArgumentException e) {
            return false;
        }
    }

    private int unknownCount() {
        int n = 0;
        for (Group g : all.values()) {
            if (!g.known()) {
                n++;
            }
        }
        return n;
    }

    private static Group copy(Group g) {
        Group c = new Group(g.id);
        restore(c, g);
        return c;
    }

    private static void restore(Group g, Group from) {
        g.salt = from.salt;
        g.creator = from.creator;
        g.version = from.version;
        g.title = from.title;
        g.members = from.members;
        g.left = from.left;
        g.pendingVersion = from.pendingVersion;
        g.pendingTitle = from.pendingTitle;
        g.pending = from.pending;
        if (g.posts != from.posts && !from.posts.isEmpty()) {
            g.posts.clear();
            g.posts.addAll(from.posts);
        }
    }

    // ---- Helpers ------------------------------------------------------------------------

    private void publish(Group g, List<String> recipients) throws Exception {
        g.version++;
        save(g);
        List<Content> parts = new ArrayList<>();
        for (int first = 0; first < g.members.size(); first += Content.MEMBERS_PER_PART) {
            List<String> part = g.members.subList(first, Math.min(g.members.size(), first + Content.MEMBERS_PER_PART));
            parts.add(Content.groupState(g.id, g.salt, g.version, g.title, g.members.size(), first, new ArrayList<>(part)));
        }
        for (String link : recipients) {
            Chat.Peer p = peer(link);
            if (p != null && p.status != Chat.Status.BLOCKED) {
                for (Content part : parts) {
                    chat.enqueue(p, part);
                }
            }
        }
        chat.changed(g.id);
    }

    /** The peer for a member, added as hidden if new; null for ourselves. */
    private Chat.Peer peer(String link) throws Exception {
        String id = idOf(link);
        if (id.equals(chat.me.id)) {
            return null;
        }
        return chat.peer(Identity.fromCard(link), Chat.Status.HIDDEN);
    }

    boolean isMember(Group g, String id) {
        for (String link : g.members) {
            if (idOf(link).equals(id)) {
                return true;
            }
        }
        return false;
    }

    static String idOf(String link) {
        try {
            return Identity.fromCard(link).id;
        } catch (Exception e) {
            return "";
        }
    }

    String nameOf(Group g, String id) {
        if (id.equals(chat.me.id)) {
            return "Вы";
        }
        Chat.Peer p = chat.peers.get(id);
        return p != null ? p.who.display : "Участник";
    }

    // ---- On disk ------------------------------------------------------------------------

    void save(Group g) throws IOException {
        chat.write(FILE_PREFIX + g.id, out -> {
            out.writeUTF(g.id);
            out.write(g.salt);
            out.writeUTF(g.creator);
            out.writeInt(g.version);
            out.writeUTF(g.title);
            out.writeBoolean(g.left);
            out.writeInt(g.read);
            out.writeInt(g.nextNumber);
            out.writeShort(g.members.size());
            for (String link : g.members) {
                out.writeUTF(link);
            }
            out.writeInt(g.pendingVersion);
            out.writeUTF(g.pendingTitle);
            out.writeShort(g.pending.length);
            for (String link : g.pending) {
                out.writeUTF(link == null ? "" : link);
            }
            out.writeInt(g.posts.size());
            for (Post p : g.posts) {
                out.writeUTF(p.author);
                out.writeInt(p.number);
                out.writeLong(p.time);
                byte[] content = p.content.toBytes(false);
                out.writeShort(content.length);
                out.write(content);
            }
        });
    }

    void load() {
        File[] files = chat.root.listFiles((dir, name) -> name.startsWith(FILE_PREFIX) && !name.endsWith(".tmp"));
        if (files == null) {
            return;
        }
        for (File f : files) {
            try (DataInputStream in = chat.input(f)) {
                Group g = new Group(in.readUTF());
                in.readFully(g.salt);
                g.creator = in.readUTF();
                g.version = in.readInt();
                g.title = in.readUTF();
                g.left = in.readBoolean();
                g.read = in.readInt();
                g.nextNumber = in.readInt();
                int members = in.readUnsignedShort();
                for (int i = 0; i < members; i++) {
                    g.members.add(in.readUTF());
                }
                g.pendingVersion = in.readInt();
                g.pendingTitle = in.readUTF();
                g.pending = new String[in.readUnsignedShort()];
                for (int i = 0; i < g.pending.length; i++) {
                    String link = in.readUTF();
                    g.pending[i] = link.isEmpty() ? null : link;
                }
                int posts = in.readInt();
                for (int i = 0; i < posts; i++) {
                    String author = in.readUTF();
                    int number = in.readInt();
                    long time = in.readLong();
                    byte[] content = new byte[in.readUnsignedShort()];
                    in.readFully(content);
                    g.posts.add(new Post(author, number, time, Content.fromBytes(content)));
                }
                if (in.read() != -1 || !f.getName().equals(FILE_PREFIX + g.id)) {
                    throw new IOException("Bad group file");
                }
                all.put(g.id, g);
            } catch (Exception e) {
                chat.unreadableFiles.add(f.getName());
            }
        }
    }
}
