package mesh.core;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;

/**
 * The open nodes this device knows: other Mesh users whose address can be
 * reached without talking to them first. Only they can hold mailboxes.
 *
 * A node is named by the 16-byte id of its chat key, the same id that names a
 * contact. Distance between nodes is XOR of ids, as in Kademlia.
 *
 * Every entry remembers the peer it came from: a contact, or a member of a
 * common group. A stranger cannot add one. Nobody else can put a node
 * into this list: not strangers who write to us, and not nodes named by other
 * nodes. One friend can fill only a few entries (settings.contactsPerFriend),
 * so a friend who is the adversary, or was fooled by it, can spoil only that
 * many.
 */
final class Contacts {
    private final Settings settings;

    static final class Contact {
        final byte[] id;
        InetSocketAddress address;
        final String via; // id of the friend this came from
        long lastHeard; // when it last answered us, 0 if never
        int fails; // requests in a row it did not answer
        final long added;

        Contact(byte[] id, InetSocketAddress address, String via, long added) {
            this.id = id;
            this.address = address;
            this.via = via;
            this.added = added;
        }

        String name() {
            return Identity.b64(id);
        }
    }

    private final List<Contact> all = new ArrayList<>();
    private final byte[] me;

    Contacts(byte[] me, Settings settings) {
        this.me = me;
        this.settings = settings;
    }

    List<Contact> all() {
        return Collections.unmodifiableList(all);
    }

    Contact find(byte[] id) {
        for (Contact c : all) {
            if (Arrays.equals(c.id, id)) {
                return c;
            }
        }
        return null;
    }

    /**
     * A friend told us about an open node. A known node gets the newer address;
     * a new one is added if the friend has room left.
     */
    void addFromFriend(byte[] id, InetSocketAddress address, String friend, long now) {
        if (Arrays.equals(id, me)) {
            return;
        }
        Contact known = find(id);
        if (known != null) {
            if (known.fails > 0 || known.lastHeard == 0) {
                known.address = address; // the old address did not work anyway
            }
            return;
        }
        List<Contact> fromFriend = new ArrayList<>();
        for (Contact c : all) {
            if (c.via.equals(friend)) {
                fromFriend.add(c);
            }
        }
        if (fromFriend.size() >= settings.contactsPerFriend) {
            all.remove(worst(fromFriend));
        }
        if (all.size() >= settings.contactsLimit) {
            all.remove(worst(all));
        }
        all.add(new Contact(id, address, friend, now));
    }

    /** The node answered from this address. */
    void heard(byte[] id, InetSocketAddress from, long now) {
        Contact c = find(id);
        if (c != null) {
            c.address = from;
            c.lastHeard = now;
            c.fails = 0;
        }
    }

    void failed(byte[] id) {
        Contact c = find(id);
        if (c != null) {
            c.fails++;
        }
    }

    /** Forgets everything a former friend told us. */
    void dropFriend(String friend) {
        all.removeIf(c -> c.via.equals(friend));
    }

    /**
     * Nodes ordered by distance to a key, the ones that answered last time
     * first. A node that failed is kept: home and work addresses last for days,
     * and it is likely to come back at the same one.
     */
    List<Contact> closest(byte[] key, int count) {
        List<Contact> sorted = new ArrayList<>(all);
        sorted.sort(Comparator.comparing((Contact c) -> c.fails >= settings.contactFailsBeforeLast)
                .thenComparing(c -> c.id, (a, b) -> compareDistance(a, b, key)));
        return sorted.subList(0, Math.min(count, sorted.size()));
    }

    /** Some nodes that answered recently, in random order, to tell a friend about. */
    List<Contact> sample(int count, long now, long fresh, java.util.Random random) {
        List<Contact> alive = new ArrayList<>();
        for (Contact c : all) {
            if (c.lastHeard > 0 && now - c.lastHeard < fresh) {
                alive.add(c);
            }
        }
        Collections.shuffle(alive, random);
        return alive.subList(0, Math.min(count, alive.size()));
    }

    /** The entry to drop first: one that fails, then the oldest. */
    private static Contact worst(List<Contact> list) {
        Contact worst = list.get(0);
        for (Contact c : list) {
            boolean worse = c.fails > worst.fails || (c.fails == worst.fails && c.added < worst.added);
            if (worse) {
                worst = c;
            }
        }
        return worst;
    }

    /** Negative if a is closer to key than b. */
    static int compareDistance(byte[] a, byte[] b, byte[] key) {
        for (int i = 0; i < key.length; i++) {
            int da = (a[i] ^ key[i]) & 0xff;
            int db = (b[i] ^ key[i]) & 0xff;
            if (da != db) {
                return Integer.compare(da, db);
            }
        }
        return 0;
    }

    // ---- On disk and on the wire ----------------------------------------------

    void save(DataOutputStream out) throws IOException {
        out.writeShort(all.size());
        for (Contact c : all) {
            out.write(c.id);
            writeAddress(out, c.address);
            out.writeUTF(c.via);
            out.writeLong(c.lastHeard);
            out.writeInt(c.fails);
            out.writeLong(c.added);
        }
    }

    void load(DataInputStream in) throws IOException {
        int n = in.readUnsignedShort();
        if (n > settings.contactsLimit) {
            throw new IOException("Too many contacts");
        }
        all.clear();
        for (int i = 0; i < n; i++) {
            byte[] id = readId(in);
            InetSocketAddress address = readAddress(in);
            String via = in.readUTF();
            long lastHeard = in.readLong();
            int fails = in.readInt();
            Contact c = new Contact(id, address, via, in.readLong());
            c.lastHeard = lastHeard;
            c.fails = fails;
            all.add(c);
        }
    }

    static byte[] readId(DataInputStream in) throws IOException {
        byte[] id = new byte[16];
        in.readFully(id);
        return id;
    }

    static void writeAddress(DataOutputStream out, InetSocketAddress a) throws IOException {
        byte[] ip = a.getAddress().getAddress();
        out.writeByte(ip.length);
        out.write(ip);
        out.writeShort(a.getPort());
    }

    static InetSocketAddress readAddress(DataInputStream in) throws IOException {
        int length = in.readUnsignedByte();
        if (length != 4 && length != 16) {
            throw new IOException("Bad address");
        }
        byte[] ip = new byte[length];
        in.readFully(ip);
        int port = in.readUnsignedShort();
        return new InetSocketAddress(InetAddress.getByAddress(ip), port);
    }
}
