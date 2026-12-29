package mesh.core;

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
 * deposits and greetings, and what extensions add. It is signed by the sender
 * but not encrypted. Items inside deposits are encrypted end to end by Node.
 *
 * Layout: "MOv1", type, sender's public key (91 bytes), time, body, signature.
 * Packets between peers start with a 16-byte recipient id and are told apart by the
 * first four bytes.
 */
public final class OverlayPacket {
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

    /** Types from here on belong to extensions, see Mailboxes.Extension. The channels of the messenger have 11 to 17. */
    static final int FIRST_OF_EXTENSIONS = 11;

    public interface Body {
        void write(DataOutputStream out) throws IOException;
    }

    public final int type;
    final byte[] senderKey;
    public final byte[] senderId;
    public final long time;
    final byte[] body;

    private OverlayPacket(int type, byte[] senderKey, long time, byte[] body) throws Exception {
        this.type = type;
        this.senderKey = senderKey;
        this.senderId = Arrays.copyOf(Identity.hash(senderKey), 16);
        this.time = time;
        this.body = body;
    }

    public DataInputStream read() {
        return new DataInputStream(new ByteArrayInputStream(body));
    }

    static boolean looksLikeOne(byte[] bytes) {
        return bytes.length > MAGIC.length && Arrays.equals(Arrays.copyOf(bytes, MAGIC.length), MAGIC);
    }

    public static byte[] make(Identity me, int type, long time, Body body) throws Exception {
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
    public static OverlayPacket parse(byte[] bytes) {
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
