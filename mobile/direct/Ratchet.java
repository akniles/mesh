package mesh.direct;

import de.connect2x.trixnity.vodozemac.Curve25519PublicKey;
import de.connect2x.trixnity.vodozemac.olm.Account;
import de.connect2x.trixnity.vodozemac.olm.OlmMessage;
import de.connect2x.trixnity.vodozemac.olm.OlmSessionConfig;
import de.connect2x.trixnity.vodozemac.olm.Session;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.util.Arrays;

/**
 * Encryption of the items in one private chat, with keys that change all the
 * time: every item has its own key, and every reply brings a new secret. Keys
 * are destroyed after use. So someone who steals our keys today cannot read
 * what was sent before, and loses access after a few new messages each way.
 *
 * The algorithm is Olm (Double Ratchet) from the vodozemac library. This class
 * decides which session to use and what to do when one breaks. SECURITY.md
 * explains it for people.
 *
 * Starting. Either side can start a session once it knows the other's session
 * identity and start key (see OwnKeys): from the contact link or from any
 * packet of the peer. If both start at once, both sessions can be read, and
 * both sides end up writing in the one started by the side that leads: the one
 * with the smaller id.
 *
 * Breaking. If the peer cannot read an item, it says which one (Chat puts
 * `unread` into its packets) together with a fresh start key, and we start
 * again. Nothing is lost: an item stays with the sender until it is read.
 *
 * Nothing here is saved to disk by itself. A caller changes a copy, saves it,
 * and only then uses it. This matters: encrypting twice from the same saved
 * state would use one key for two items.
 */
final class Ratchet {
    static final int DIGEST = 8;
    private static final int FIRST = 0, LATER = 1; // Olm message types: an item that starts a session, any other item

    /** We have no key for this item. */
    static final class Unreadable extends Exception {
        Unreadable(String why) {
            super(why);
        }
    }

    private final boolean weLead;
    byte[] peerIdentity, peerStartKey; // null until we know them
    private String ours = "", theirs = ""; // the session we started and the one the peer started, or ""
    private boolean useOurs = true; // which one we write in
    boolean ready; // the peer can write to us, so our packets need no start key
    boolean confirmed; // the peer has proved that it owns peerIdentity; it cannot change any more
    byte[] unread; // digest of the peer's item that we cannot read, or null

    Ratchet(String me, String peer) {
        weLead = me.compareTo(peer) < 0;
    }

    private Ratchet(Ratchet from) {
        weLead = from.weLead;
        peerIdentity = from.peerIdentity;
        peerStartKey = from.peerStartKey;
        ours = from.ours;
        theirs = from.theirs;
        useOurs = from.useOurs;
        ready = from.ready;
        confirmed = from.confirmed;
        unread = from.unread;
    }

    Ratchet copy() {
        return new Ratchet(this);
    }

    static byte[] digest(byte[] item) throws Exception {
        return Arrays.copyOf(Identity.hash(item), DIGEST);
    }

    // ---- The peer's keys ------------------------------------------------------------------

    enum Learned { NOTHING, NEW_START_KEY, NEW_IDENTITY, REFUSED }

    /** Keys from the peer's link or packet. */
    Learned learn(byte[] identity, byte[] startKey) {
        if (OwnKeys.same(identity, peerIdentity) && OwnKeys.same(startKey, peerStartKey)) {
            return Learned.NOTHING;
        }
        if (!OwnKeys.isSafe(identity) || !OwnKeys.isSafe(startKey)) {
            return Learned.REFUSED;
        }
        if (OwnKeys.same(identity, peerIdentity)) {
            peerStartKey = startKey;
            return Learned.NEW_START_KEY;
        }
        if (confirmed) {
            return Learned.REFUSED;
        }
        peerIdentity = identity;
        peerStartKey = startKey;
        restart(); // what we encrypted so far was for the wrong key
        return Learned.NEW_IDENTITY;
    }

    /** Our next item starts a new session. The old one from the peer stays: its items may still be on their way. */
    void restart() {
        ours = "";
        useOurs = true;
        ready = false;
    }

    /** The peer has shown that it can read us or write to us. */
    void works() {
        ready = true;
        confirmed = true;
    }

    // ---- Items --------------------------------------------------------------------------------

    boolean canEncrypt() {
        return !current().isEmpty() || peerStartKey != null;
    }

    private String current() {
        return useOurs ? ours : theirs;
    }

    byte[] encrypt(OwnKeys me, byte[] plain) {
        try (Session s = current().isEmpty() ? start(me) : load(current())) {
            OlmMessage.Bytes item = s.encrypt(plain);
            byte[] bytes = item.getBytes();
            if (useOurs) {
                ours = Pickle.save(s);
            } else {
                theirs = Pickle.save(s);
            }
            return ByteBuffer.allocate(1 + bytes.length)
                    .put((byte) (item instanceof OlmMessage.PreKey ? FIRST : LATER)).put(bytes).array();
        }
    }

    private Session start(OwnKeys me) {
        try (Curve25519PublicKey identity = Curve25519PublicKey.Companion.invoke(peerIdentity);
             Curve25519PublicKey startKey = Curve25519PublicKey.Companion.invoke(peerStartKey);
             OlmSessionConfig config = OlmSessionConfig.Companion.v1()) {
            return me.account().createOutboundSession(identity, startKey, config);
        }
    }

    byte[] decrypt(OwnKeys me, byte[] item) throws Unreadable {
        if (item.length < 2) {
            throw new Unreadable("empty");
        }
        byte[] body = Arrays.copyOfRange(item, 1, item.length);
        try {
            byte[] plain = item[0] == FIRST ? decryptFirst(me, body) : decryptLater(body);
            works();
            unread = null;
            return plain;
        } catch (Exception e) { // the library throws checked exceptions without declaring them
            throw new Unreadable(e.getMessage());
        }
    }

    private byte[] decryptFirst(OwnKeys me, byte[] body) throws Unreadable {
        OlmMessage.PreKey.Bytes item = OlmMessage.PreKey.Bytes.Companion.invoke(body);
        if (!theirs.isEmpty()) {
            try (Session s = load(theirs)) {
                if (s.getSessionId().equals(item.getSessionKeys().getSessionId())) {
                    byte[] plain = s.decrypt(item);
                    readInTheirs(s);
                    return plain;
                }
            }
        }
        Curve25519PublicKey sender = item.getSessionKeys().getIdentityKey();
        if (!OwnKeys.same(sender.getBytes(), peerIdentity)) {
            throw new Unreadable("another identity");
        }
        Account.InboundSessionCreationResult<byte[]> started = me.account().createInboundSession(item, sender);
        try (Session s = started.getSession()) {
            readInTheirs(s);
        }
        return started.getPlaintext().getValue();
    }

    private byte[] decryptLater(byte[] body) throws Unreadable {
        OlmMessage.Normal.Bytes item = OlmMessage.Normal.Bytes.Companion.invoke(body);
        for (String session : new String[]{theirs, ours}) {
            if (session.isEmpty()) {
                continue;
            }
            try (Session s = load(session)) {
                byte[] plain = s.decrypt(item);
                if (session.equals(theirs)) {
                    readInTheirs(s);
                } else {
                    readInOurs(s);
                }
                return plain;
            } catch (Exception e) {
                // Not from this session.
            }
        }
        throw new Unreadable("no session for it");
    }

    private void readInTheirs(Session s) {
        theirs = Pickle.save(s);
        if (ours.isEmpty() || !weLead) {
            useOurs = false;
        }
    }

    private void readInOurs(Session s) {
        ours = Pickle.save(s);
        if (weLead) {
            useOurs = true;
        }
    }

    static boolean startsSession(byte[] item) {
        return item.length > 0 && item[0] == FIRST;
    }

    private static Session load(String saved) {
        return Pickle.loadSession(saved);
    }

    // ---- On disk --------------------------------------------------------------------------------

    void save(DataOutputStream out) throws IOException {
        writeKey(out, peerIdentity);
        writeKey(out, peerStartKey);
        writeLong(out, ours);
        writeLong(out, theirs);
        out.writeBoolean(useOurs);
        out.writeBoolean(ready);
        out.writeBoolean(confirmed);
        writeKey(out, unread);
    }

    void load(DataInputStream in) throws IOException {
        peerIdentity = readKey(in);
        peerStartKey = readKey(in);
        ours = readLong(in);
        theirs = readLong(in);
        useOurs = in.readBoolean();
        ready = in.readBoolean();
        confirmed = in.readBoolean();
        unread = readKey(in);
    }

    private static void writeKey(DataOutputStream out, byte[] key) throws IOException {
        out.writeByte(key == null ? 0 : key.length);
        if (key != null) {
            out.write(key);
        }
    }

    private static byte[] readKey(DataInputStream in) throws IOException {
        byte[] key = new byte[in.readUnsignedByte()];
        in.readFully(key);
        return key.length == 0 ? null : key;
    }

    // A session that skipped many items may not fit writeUTF.
    private static void writeLong(DataOutputStream out, String s) throws IOException {
        byte[] bytes = Identity.utf(s);
        out.writeInt(bytes.length);
        out.write(bytes);
    }

    private static String readLong(DataInputStream in) throws IOException {
        int n = in.readInt();
        if (n < 0 || n > in.available()) {
            throw new IOException("Damaged session");
        }
        byte[] bytes = new byte[n];
        in.readFully(bytes);
        return new String(bytes, java.nio.charset.StandardCharsets.UTF_8);
    }
}
