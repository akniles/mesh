package mesh.direct;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * What one numbered item in a conversation carries. The transport (direct
 * UDP, mailboxes, channel nodes) moves items without looking inside;
 * this class is the only place that knows the kinds.
 *
 * A new kind is a new constant, a factory, and a case in write and read.
 * Older clients keep an item of a kind they do not know as UNKNOWN and show
 * that a newer version is needed; it still counts as delivered.
 *
 * The limits below are part of the protocol: a receiver drops items that
 * break them, so they must not differ between clients. Tuning that only the
 * sender applies (how big a picture it sends) is in Settings.
 */
final class Content {
    static final int TEXT = 1;
    static final int REACTION = 2;
    static final int MEDIA = 3; // a picture: one header item, then data items
    static final int GROUP_STATE = 4; // who is in a group; only its creator sends it
    static final int GROUP_POST = 5; // an item of another kind, posted in a group
    static final int GROUP_LEAVE = 6; // a member tells the creator it left
    static final int UNKNOWN = 0;

    static final int MAX_TEXT = 500; // UTF-16 units
    static final int MAX_EMOJI = 16;
    static final int MAX_TITLE = 64;
    static final int MAX_MIME = 40;
    static final int MAX_MEMBERS = 256;
    static final int MAX_MEDIA_BYTES = 1 << 20;
    static final int MEDIA_PART = 1024; // data bytes per item; keeps every Chat packet under 4096 bytes
    static final int MEMBERS_PER_PART = 5; // a card is up to 350 bytes; five keep the packet under 4096

    /** Points at an item: a group post, a channel post, or a message in a private chat. */
    static final class Ref {
        final String conversation; // group or channel id; "" in a private chat
        final String author; // id of whoever wrote it
        final int number; // its number in the author's stream, group posts, or channel posts

        Ref(String conversation, String author, int number) {
            this.conversation = conversation;
            this.author = author;
            this.number = number;
        }

        String key() {
            return conversation + "/" + author + "/" + number;
        }
    }

    final int kind;
    String text = ""; // TEXT; caption of a MEDIA header; title of a group
    Ref target; // REACTION
    String emoji = ""; // REACTION; empty removes our reaction
    byte[] mediaId; // MEDIA, 8 random bytes chosen by the sender
    String mime = ""; // MEDIA header
    int total; // MEDIA header: size of the whole picture
    int offset = -1; // MEDIA data item: where its bytes go; -1 in the header
    int length; // MEDIA data item: how many bytes
    byte[] data; // MEDIA data item: the bytes; null when kept on disk instead
    String group = ""; // GROUP_*
    int version; // GROUP_STATE
    byte[] salt; // GROUP_STATE: the group id is a hash of the creator's id and this, so only the creator can send a state
    int memberCount; // GROUP_STATE: members in this version; the list comes in parts of MEMBERS_PER_PART
    int first; // GROUP_STATE: index of the first member in this part
    List<String> members = Collections.emptyList(); // GROUP_STATE: cards (see Identity), this part only
    int number; // GROUP_POST: the author's post number in the group
    Content inner; // GROUP_POST
    byte[] unknown; // UNKNOWN: the item as received, kept as is

    private Content(int kind) {
        this.kind = kind;
    }

    static Content text(String text) {
        Content c = new Content(TEXT);
        c.text = text;
        return c;
    }

    static Content reaction(Ref target, String emoji) {
        Content c = new Content(REACTION);
        c.target = target;
        c.emoji = emoji;
        return c;
    }

    static Content mediaHeader(byte[] mediaId, String mime, int total, String caption) {
        Content c = new Content(MEDIA);
        c.mediaId = mediaId;
        c.mime = mime;
        c.total = total;
        c.text = caption;
        return c;
    }

    static Content mediaData(byte[] mediaId, int offset, int length) {
        Content c = new Content(MEDIA);
        c.mediaId = mediaId;
        c.offset = offset;
        c.length = length;
        return c;
    }

    /** One part of a member list: members first .. first + part.size() of total. */
    static Content groupState(String group, byte[] salt, int version, String title, int total, int first, List<String> part) {
        Content c = new Content(GROUP_STATE);
        c.group = group;
        c.salt = salt;
        c.version = version;
        c.text = title;
        c.memberCount = total;
        c.first = first;
        c.members = part;
        return c;
    }

    static Content groupPost(String group, int number, Content inner) {
        Content c = new Content(GROUP_POST);
        c.group = group;
        c.number = number;
        c.inner = inner;
        return c;
    }

    static Content groupLeave(String group) {
        Content c = new Content(GROUP_LEAVE);
        c.group = group;
        return c;
    }

    boolean isMediaHeader() {
        return kind == MEDIA && offset < 0;
    }

    /** One of the many items a picture is sent in, here or in a group. */
    boolean isPicturePart() {
        return kind == MEDIA && offset >= 0 || kind == GROUP_POST && inner.isPicturePart();
    }

    /** Shown as a line of its own: a text, a picture, or something only a newer version shows. */
    boolean standsAlone() {
        return kind == TEXT || isMediaHeader() || kind == UNKNOWN;
    }

    /** Bytes we could not read: a newer client, or a broken one. */
    static Content unreadable(byte[] bytes) {
        Content c = new Content(UNKNOWN);
        c.unknown = bytes;
        return c;
    }

    /** What a client without this kind shows instead. */
    String fallback() {
        return kind == TEXT ? text : "Это сообщение видно в новой версии Mesh.";
    }

    // ---- Bytes ----------------------------------------------------------------------

    /** With data: for the wire. Without: for our own files, where media bytes live in MediaFiles. */
    byte[] toBytes(boolean withData) throws IOException {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        write(new DataOutputStream(buf), withData);
        return buf.toByteArray();
    }

    static Content fromBytes(byte[] bytes) throws IOException {
        DataInputStream in = new DataInputStream(new ByteArrayInputStream(bytes));
        Content c = read(in);
        if (in.read() != -1) {
            throw new IOException("Trailing bytes in content");
        }
        return c;
    }

    private void write(DataOutputStream out, boolean withData) throws IOException {
        out.writeByte(kind);
        if (kind == UNKNOWN) {
            out.write(unknown); // only ever written to our own files
            return;
        }
        switch (kind) {
            case TEXT:
                out.writeUTF(text);
                break;
            case REACTION:
                out.writeUTF(target.conversation);
                out.writeUTF(target.author);
                out.writeInt(target.number);
                out.writeUTF(emoji);
                break;
            case MEDIA:
                out.write(mediaId);
                out.writeInt(offset);
                if (offset < 0) {
                    out.writeUTF(mime);
                    out.writeInt(total);
                    out.writeUTF(text);
                } else {
                    out.writeShort(length);
                    out.writeBoolean(withData);
                    if (withData) {
                        out.write(data, 0, length);
                    }
                }
                break;
            case GROUP_STATE:
                out.writeUTF(group);
                out.write(salt);
                out.writeInt(version);
                out.writeUTF(text);
                out.writeShort(memberCount);
                out.writeShort(first);
                out.writeShort(members.size());
                for (String link : members) {
                    out.writeUTF(link);
                }
                break;
            case GROUP_POST:
                out.writeUTF(group);
                out.writeInt(number);
                inner.write(out, withData);
                break;
            case GROUP_LEAVE:
                out.writeUTF(group);
                break;
            default:
                throw new IOException("Unknown kind " + kind);
        }
    }

    private static Content read(DataInputStream in) throws IOException {
        int kind = in.readUnsignedByte();
        Content c = new Content(kind);
        switch (kind) {
            case TEXT:
                c.text = in.readUTF();
                check(!c.text.isEmpty() && c.text.length() <= MAX_TEXT);
                break;
            case REACTION:
                c.target = new Ref(in.readUTF(), in.readUTF(), in.readInt());
                c.emoji = in.readUTF();
                check(c.emoji.length() <= MAX_EMOJI && c.target.number > 0);
                break;
            case MEDIA:
                c.mediaId = new byte[8];
                in.readFully(c.mediaId);
                c.offset = in.readInt();
                if (c.offset < 0) {
                    c.mime = in.readUTF();
                    c.total = in.readInt();
                    c.text = in.readUTF();
                    check(c.mime.startsWith("image/") && c.mime.length() <= MAX_MIME);
                    check(c.total > 0 && c.total <= MAX_MEDIA_BYTES && c.text.length() <= MAX_TEXT);
                } else {
                    c.length = in.readUnsignedShort();
                    check(c.length > 0 && c.length <= MEDIA_PART && c.offset + c.length <= MAX_MEDIA_BYTES);
                    if (in.readBoolean()) {
                        c.data = new byte[c.length];
                        in.readFully(c.data);
                    }
                }
                break;
            case GROUP_STATE:
                c.group = in.readUTF();
                c.salt = new byte[16];
                in.readFully(c.salt);
                c.version = in.readInt();
                c.text = in.readUTF();
                c.memberCount = in.readUnsignedShort();
                c.first = in.readUnsignedShort();
                int n = in.readUnsignedShort();
                check(n <= MEMBERS_PER_PART && c.memberCount <= MAX_MEMBERS && c.first + n <= c.memberCount);
                check(c.text.length() <= MAX_TITLE && c.version > 0);
                c.members = new ArrayList<>();
                for (int i = 0; i < n; i++) {
                    c.members.add(in.readUTF());
                }
                break;
            case GROUP_POST:
                c.group = in.readUTF();
                c.number = in.readInt();
                in.mark(1);
                int innerKind = in.read();
                in.reset();
                // Checked before reading, so nesting cannot go deep.
                check(c.number > 0 && innerKind != GROUP_POST && innerKind != GROUP_STATE && innerKind != GROUP_LEAVE);
                c.inner = read(in);
                break;
            case GROUP_LEAVE:
                c.group = in.readUTF();
                break;
            case UNKNOWN:
                c.unknown = new byte[in.available()];
                in.readFully(c.unknown);
                break;
            default:
                byte[] rest = new byte[in.available()];
                in.readFully(rest);
                return unreadable(concat((byte) kind, rest));
        }
        return c;
    }

    private static void check(boolean ok) throws IOException {
        if (!ok) {
            throw new IOException("Content breaks a protocol limit");
        }
    }

    private static byte[] concat(byte first, byte[] rest) {
        byte[] all = new byte[rest.length + 1];
        all[0] = first;
        System.arraycopy(rest, 0, all, 1, rest.length);
        return all;
    }
}
