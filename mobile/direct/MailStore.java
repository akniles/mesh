package mesh.direct;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Mail this device keeps for others while it is open.
 *
 * Every item is a packet sealed for its recipient (see Identity.seal). We
 * read only its envelope: the recipient's id and the sender's key. The
 * sender numbers its items; what an item holds is up to the app: a message,
 * part of a picture, a reaction. Item 0 is special by convention: the
 * sender's latest acknowledgement and mailbox record. A new deposit by the
 * sender replaces its old item with the same number.
 *
 * Limits, in bytes, keep one depositor from filling the disk or pushing out
 * someone's real mail: storeTotalBytes in all, storeRecipientBytes per
 * recipient, storeDepositorBytes per depositor and recipient. A depositor
 * over its limit loses its own oldest items; when a recipient's box is full,
 * the depositor with the most bytes there loses its oldest one.
 */
final class MailStore {
    static final int ENVELOPE = 107; // recipient id and sender key, see Identity.seal
    private final Settings settings;

    MailStore(Settings settings) {
        this.settings = settings;
    }

    static final class Item {
        final String source; // the chat sender, from the packet itself
        final String depositor; // who handed it to us: the sender, or another mailbox node
        final int number;
        final byte[] packet;
        final byte[] digest;
        final long expires;
        final Set<String> copiedTo = new HashSet<>(); // mailbox nodes we gave a copy to

        Item(String source, String depositor, int number, byte[] packet, long expires) throws Exception {
            this.source = source;
            this.depositor = depositor;
            this.number = number;
            this.packet = packet;
            this.digest = digestOf(packet);
            this.expires = expires;
        }
    }

    final Map<String, List<Item>> byRecipient = new LinkedHashMap<>();

    static byte[] digestOf(byte[] packet) throws Exception {
        return Arrays.copyOf(Identity.hash(packet), 8);
    }

    int size() {
        int n = 0;
        for (List<Item> items : byRecipient.values()) {
            n += items.size();
        }
        return n;
    }

    List<Item> waitingFor(String recipient) {
        List<Item> items = byRecipient.get(recipient);
        return items == null ? new ArrayList<Item>() : items;
    }

    /** Keeps a deposit. Returns false if it was refused; a repeated deposit counts as kept. */
    boolean keep(String recipient, String depositor, int number, byte[] packet, long now) throws Exception {
        if (number < 0 || packet.length <= ENVELOPE || packet.length > Math.min(settings.storeItemBytes, Math.min(settings.storeDepositorBytes, settings.storeRecipientBytes)) || !Identity.dest(packet).equals(recipient)) {
            return false;
        }
        String source = Identity.source(packet);
        List<Item> items = byRecipient.get(recipient);
        if (items == null && byRecipient.size() >= settings.storeRecipients) {
            return false;
        }
        if (items == null) {
            items = new ArrayList<>();
            byRecipient.put(recipient, items);
        }
        for (Iterator<Item> it = items.iterator(); it.hasNext(); ) {
            Item old = it.next();
            if (old.source.equals(source) && old.number == number) {
                if (!depositor.equals(source) || Arrays.equals(old.digest, digestOf(packet))) {
                    return true; // only the sender itself may replace its item
                }
                it.remove();
            }
        }
        while (bytes(items, depositor) + packet.length > settings.storeDepositorBytes) {
            removeOldestFrom(items, depositor);
        }
        if (depositorBytes(depositor) + packet.length > settings.storeDepositorTotalBytes) {
            if (items.isEmpty()) {
                byRecipient.remove(recipient);
            }
            return false; // one key cannot fill the disk; many keys still can, see MAILBOXES.md
        }
        while (bytes(items, null) + packet.length > settings.storeRecipientBytes) {
            removeOldestFrom(items, busiestDepositor(items));
        }
        if (totalBytes() + packet.length > settings.storeTotalBytes) {
            if (items.isEmpty()) {
                byRecipient.remove(recipient);
            }
            return false;
        }
        items.add(new Item(source, depositor, number, packet, now + settings.storeTtlMs));
        return true;
    }

    /** The recipient has these; forget them. Returns true if anything was removed. */
    boolean taken(String recipient, List<byte[]> digests) {
        List<Item> items = byRecipient.get(recipient);
        if (items == null) {
            return false;
        }
        boolean removed = items.removeIf(item -> {
            for (byte[] d : digests) {
                if (Arrays.equals(item.digest, d)) {
                    return true;
                }
            }
            return false;
        });
        if (items.isEmpty()) {
            byRecipient.remove(recipient);
        }
        return removed;
    }

    boolean expire(long now) {
        boolean removed = false;
        for (Iterator<List<Item>> lists = byRecipient.values().iterator(); lists.hasNext(); ) {
            List<Item> items = lists.next();
            removed |= items.removeIf(item -> item.expires <= now);
            if (items.isEmpty()) {
                lists.remove();
            }
        }
        return removed;
    }

    private static void removeOldestFrom(List<Item> items, String depositor) {
        for (Iterator<Item> it = items.iterator(); it.hasNext(); ) {
            if (it.next().depositor.equals(depositor)) {
                it.remove();
                return;
            }
        }
    }

    /** Bytes kept for one recipient, from one depositor or, if null, from all. */
    private static int bytes(List<Item> items, String depositor) {
        int n = 0;
        for (Item item : items) {
            if (depositor == null || item.depositor.equals(depositor)) {
                n += item.packet.length;
            }
        }
        return n;
    }

    private int depositorBytes(String depositor) {
        int n = 0;
        for (List<Item> items : byRecipient.values()) {
            n += bytes(items, depositor);
        }
        return n;
    }

    private int totalBytes() {
        int n = 0;
        for (List<Item> items : byRecipient.values()) {
            n += bytes(items, null);
        }
        return n;
    }

    private static String busiestDepositor(List<Item> items) {
        Map<String, Integer> counts = new LinkedHashMap<>();
        for (Item item : items) {
            counts.merge(item.depositor, item.packet.length, Integer::sum);
        }
        String busiest = null;
        for (Map.Entry<String, Integer> e : counts.entrySet()) {
            if (busiest == null || e.getValue() > counts.get(busiest)) {
                busiest = e.getKey();
            }
        }
        return busiest;
    }

    // ---- On disk ----------------------------------------------------------------

    void save(DataOutputStream out) throws IOException {
        out.writeInt(byRecipient.size());
        for (Map.Entry<String, List<Item>> e : byRecipient.entrySet()) {
            out.writeUTF(e.getKey());
            out.writeInt(e.getValue().size());
            for (Item item : e.getValue()) {
                out.writeUTF(item.depositor);
                out.writeInt(item.number);
                out.writeLong(item.expires);
                out.writeShort(item.packet.length);
                out.write(item.packet);
            }
        }
    }

    void load(DataInputStream in) throws Exception {
        byRecipient.clear();
        int recipients = in.readInt();
        if (recipients < 0 || recipients > settings.storeRecipients) {
            throw new IOException("Too many recipients");
        }
        for (int i = 0; i < recipients; i++) {
            String recipient = in.readUTF();
            int n = in.readInt();
            if (n < 0 || n > settings.storeRecipientBytes / (ENVELOPE + 1)) {
                throw new IOException("Too many items");
            }
            List<Item> items = new ArrayList<>();
            for (int j = 0; j < n; j++) {
                String depositor = in.readUTF();
                int number = in.readInt();
                long expires = in.readLong();
                int length = in.readUnsignedShort();
                if (length > settings.storeItemBytes) {
                    throw new IOException("Mail item too large");
                }
                byte[] packet = new byte[length];
                in.readFully(packet);
                items.add(new Item(Identity.source(packet), depositor, number, packet, expires));
            }
            if (bytes(items, null) > settings.storeRecipientBytes) {
                throw new IOException("Too much mail for one recipient");
            }
            byRecipient.put(recipient, items);
        }
    }
}
