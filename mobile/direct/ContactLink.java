package mesh.direct;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.Arrays;
import java.util.List;

/**
 * The link a user gives to a new contact. It holds:
 *
 * - who the user is: the key and the name;
 * - a code. In a personal invitation it is new each time and lets one person
 *   in (see Invites). In the public link it is always the same and only lets
 *   people ask; changing it makes all public links given out before useless;
 * - the session identity and the start key, so the very first message is
 *   already encrypted with keys that change (see Ratchet);
 * - the user's mailbox nodes, so that message can be left there at once. The
 *   list gets old: a node may be gone in a few days. Then the brokers help,
 *   see Rendezvous.
 */
final class ContactLink {
    static final int INVITE = 16;
    private static final String PREFIX = "mesh://contact/3/";
    private static final String ANY_VERSION = "mesh://contact/";
    private static final int MAX_LENGTH = 1500;

    final Identity who;
    final byte[] invite;
    final byte[] sessionIdentity;
    final byte[] startKey;
    final List<Mailboxes.Box> nodes;

    private ContactLink(Identity who, byte[] invite, byte[] sessionIdentity, byte[] startKey, List<Mailboxes.Box> nodes) {
        this.who = who;
        this.invite = invite;
        this.sessionIdentity = sessionIdentity;
        this.startKey = startKey;
        this.nodes = nodes;
    }

    static String write(Identity who, byte[] invite, OwnKeys keys, List<Mailboxes.Box> nodes) {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try {
            DataOutputStream out = new DataOutputStream(bytes);
            out.write(who.pub, Identity.PUBLIC_KEY - Identity.POINT, Identity.POINT);
            out.write(invite);
            out.write(keys.identity());
            out.write(keys.startKey());
            Mailboxes.writeBoxes(out, nodes);
            out.writeUTF(who.display);
        } catch (IOException e) {
            throw new AssertionError(e); // writes to memory
        }
        return PREFIX + Identity.b64(bytes.toByteArray());
    }

    /** `me` is any identity: only the constant header of its public key is used. */
    static ContactLink parse(String link, Identity me) throws Exception {
        if (link.startsWith(ANY_VERSION) && !link.startsWith(PREFIX)) {
            throw new IOException("Эта ссылка от другой версии Mesh. Обновите приложение у обоих и попросите новую.");
        }
        try {
            if (!link.startsWith(PREFIX) || link.length() > MAX_LENGTH) {
                throw new IOException();
            }
            DataInputStream in = new DataInputStream(new ByteArrayInputStream(Identity.decode(link.substring(PREFIX.length()))));
            byte[] pub = Arrays.copyOf(me.pub, Identity.PUBLIC_KEY);
            in.readFully(pub, Identity.PUBLIC_KEY - Identity.POINT, Identity.POINT);
            byte[] invite = new byte[INVITE], sessionIdentity = new byte[OwnKeys.KEY], startKey = new byte[OwnKeys.KEY];
            in.readFully(invite);
            in.readFully(sessionIdentity);
            in.readFully(startKey);
            List<Mailboxes.Box> nodes = Mailboxes.readBoxes(in);
            Identity who = new Identity(pub, in.readUTF(), null);
            if (in.read() != -1 || !OwnKeys.isSafe(sessionIdentity) || !OwnKeys.isSafe(startKey)) {
                throw new IOException();
            }
            nodes.removeIf(node -> !UdpAddress.isPublic(node.address.getAddress())); // a link must not aim us at our own network
            return new ContactLink(who, invite, sessionIdentity, startKey, nodes);
        } catch (Exception e) {
            throw new IOException("Скопируй ссылку mesh://contact/ целиком");
        }
    }
}
