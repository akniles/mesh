package mesh.direct;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.security.KeyFactory;
import java.security.PublicKey;
import java.security.Signature;
import java.security.spec.X509EncodedKeySpec;
import java.util.Arrays;

/**
 * A packet between Mesh nodes that are not necessarily friends: mailbox
 * deposits and greetings, and channel posts. It is signed by the sender's chat key but
 * not encrypted. Messages inside deposits are encrypted end to end by Chat.
 *
 * Layout: "MOv1", type, sender's public key (91 bytes), time, body, signature.
 * Chat packets start with a 16-byte recipient id and are told apart by the
 * first four bytes.
 */
final class OverlayPacket {
    static final byte[] MAGIC = {'M', 'O', 'v', '1'};
    static final int MAX_SIZE = TcpLinks.MAX_FRAME;

    // Types.
    // 1 and 2 were PING and PONG of an earlier design; do not reuse.
    static final int STORE = 3; // keep this encrypted packet for a recipient
    static final int STORED = 4; // kept
    static final int HELLO = 5; // I am this recipient: give me my mail, and push new mail here
    static final int MAIL = 6; // mail for you
    static final int TAKEN = 7; // I have these, delete them
    static final int DIAL_ME = 8; // ask someone else to send me a PROBE
    // 9 was DIAL; do not reuse.
    static final int PROBE = 10; // if this reached you, you are open

    // Channels, see Channels.java.
    static final int CHANNEL_POST = 11; // a post, signed by the channel key
    static final int CHANNEL_NODES = 12; // the channel's title and nodes, signed by the channel key
    static final int CHANNEL_PUT = 13; // the author puts posts and nodes on its mailbox node
    static final int CHANNEL_HELD = 14; // the node has the channel up to this post
    static final int CHANNEL_GET = 15; // a subscriber asks for posts after a number
    static final int CHANNEL_POSTS = 16; // posts, nodes and reaction counts
    static final int CHANNEL_REACT = 17; // a subscriber reacts to a post

    interface Body {
        void write(DataOutputStream out) throws IOException;
    }

    final int type;
    final byte[] senderKey;
    final byte[] senderId;
    final long time;
    final byte[] body;

    private OverlayPacket(int type, byte[] senderKey, long time, byte[] body) throws Exception {
        this.type = type;
        this.senderKey = senderKey;
        this.senderId = Arrays.copyOf(Identity.hash(senderKey), 16);
        this.time = time;
        this.body = body;
    }

    DataInputStream read() {
        return new DataInputStream(new ByteArrayInputStream(body));
    }

    static boolean looksLikeOne(byte[] bytes) {
        return bytes.length > MAGIC.length && Arrays.equals(Arrays.copyOf(bytes, MAGIC.length), MAGIC);
    }

    static byte[] make(Identity me, int type, long time, Body body) throws Exception {
        ByteArrayOutputStream bodyBytes = new ByteArrayOutputStream();
        body.write(new DataOutputStream(bodyBytes));

        ByteArrayOutputStream signed = new ByteArrayOutputStream();
        DataOutputStream out = new DataOutputStream(signed);
        out.write(MAGIC);
        out.writeByte(type);
        out.write(me.pub);
        out.writeLong(time);
        out.writeShort(bodyBytes.size());
        out.write(bodyBytes.toByteArray());

        Signature s = Signature.getInstance("SHA256withECDSA");
        s.initSign(me.secret);
        s.update(signed.toByteArray());
        byte[] signature = s.sign();
        out.writeByte(signature.length);
        out.write(signature);
        byte[] packet = signed.toByteArray();
        if (packet.length > MAX_SIZE) {
            throw new IOException("Overlay packet too large");
        }
        return packet;
    }

    /** Checks the signature. Returns null for anything malformed or forged. */
    static OverlayPacket parse(byte[] bytes) {
        try {
            if (!looksLikeOne(bytes) || bytes.length > MAX_SIZE) {
                return null;
            }
            DataInputStream in = new DataInputStream(new ByteArrayInputStream(bytes));
            in.skipBytes(MAGIC.length);
            int type = in.readUnsignedByte();
            byte[] key = new byte[91];
            in.readFully(key);
            long time = in.readLong();
            byte[] body = new byte[in.readUnsignedShort()];
            in.readFully(body);
            int signedLength = bytes.length - in.available();
            byte[] signature = new byte[in.readUnsignedByte()];
            in.readFully(signature);
            if (in.read() != -1) {
                return null;
            }
            PublicKey publicKey = KeyFactory.getInstance("EC").generatePublic(new X509EncodedKeySpec(key));
            Signature s = Signature.getInstance("SHA256withECDSA");
            s.initVerify(publicKey);
            s.update(bytes, 0, signedLength);
            if (!s.verify(signature)) {
                return null;
            }
            return new OverlayPacket(type, key, time, body);
        } catch (Exception e) {
            return null;
        }
    }
}
