package mesh.direct;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;

/**
 * The link a user gives to a new contact.
 *
 * Version 1 (Identity.link) says who the user is. Version 2 adds the user's
 * mailbox nodes, so the first message can be left there at once, without
 * asking any outside service where the user is. The list gets old: a node may
 * be gone in a few days. Then the brokers help, see Rendezvous.
 *
 * Only what the user copies or pastes has version 2. Inside packets, files and
 * groups we use version 1: there it is the user's name, and nodes change.
 */
final class ContactLink {
    private static final String PREFIX = "mesh://contact/2/";
    private static final int MAX_LENGTH = 1500;

    final Identity who;
    final List<Mailboxes.Box> nodes;

    private ContactLink(Identity who, List<Mailboxes.Box> nodes) {
        this.who = who;
        this.nodes = nodes;
    }

    /** Version 1 if there are no nodes yet: older apps can read it too. */
    static String write(Identity who, List<Mailboxes.Box> nodes) {
        if (nodes.isEmpty()) {
            return who.link();
        }
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try {
            Mailboxes.writeBoxes(new DataOutputStream(bytes), nodes);
        } catch (IOException e) {
            throw new AssertionError(e); // writes to memory
        }
        return PREFIX + who.link().substring(Identity.PREFIX.length()) + "." + Identity.b64(bytes.toByteArray());
    }

    static ContactLink parse(String link) throws Exception {
        if (!link.startsWith(PREFIX)) {
            return new ContactLink(Identity.parse(link, null), new ArrayList<>());
        }
        int lastField = link.lastIndexOf('.');
        if (link.length() > MAX_LENGTH || lastField < PREFIX.length()) {
            throw new IOException("Скопируй ссылку mesh://contact/ целиком");
        }
        Identity who = Identity.parse(Identity.PREFIX + link.substring(PREFIX.length(), lastField), null);
        try {
            DataInputStream in = new DataInputStream(new ByteArrayInputStream(Identity.decode(link.substring(lastField + 1))));
            List<Mailboxes.Box> nodes = Mailboxes.readBoxes(in);
            if (in.read() != -1) {
                throw new IOException();
            }
            nodes.removeIf(node -> !UdpAddress.isPublic(node.address.getAddress())); // a link must not aim us at our own network
            return new ContactLink(who, nodes);
        } catch (IOException | IllegalArgumentException e) {
            throw new IOException("Скопируй ссылку mesh://contact/ целиком");
        }
    }
}
