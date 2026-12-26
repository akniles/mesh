package mesh.direct;

import java.io.File;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import java.util.TreeMap;

/**
 * Items that are already encrypted for a peer but not yet acknowledged, one
 * file each. Every key is used once, so when we send an item again, we send
 * the same bytes. They look the same here as on the network.
 *
 * A lost or damaged file is not a problem: Chat encrypts the item again with
 * the next key.
 */
final class Outbox {
    private final File dir;
    private final Map<String, TreeMap<Integer, byte[]>> items = new HashMap<>();

    Outbox(File root) throws IOException {
        dir = new File(root, "outbox");
        Files.createDirectories(dir.toPath());
        File[] files = dir.listFiles();
        for (File f : files == null ? new File[0] : files) {
            int dash = f.getName().lastIndexOf('-');
            byte[] item = dash < 1 ? null : read(f);
            if (item == null) {
                Files.deleteIfExists(f.toPath());
            } else {
                of(f.getName().substring(0, dash)).put(Integer.parseInt(f.getName().substring(dash + 1)), item);
            }
        }
    }

    private TreeMap<Integer, byte[]> of(String peer) {
        return items.computeIfAbsent(peer, id -> new TreeMap<>());
    }

    private File file(String peer, int number) {
        return new File(dir, peer + "-" + number);
    }

    /** Null if the file was not written to the end. */
    private static byte[] read(File file) {
        try {
            byte[] bytes = Files.readAllBytes(file.toPath());
            byte[] item = Arrays.copyOfRange(bytes, Ratchet.DIGEST, bytes.length);
            return Arrays.equals(Arrays.copyOf(bytes, Ratchet.DIGEST), Ratchet.digest(item)) ? item : null;
        } catch (Exception e) {
            return null;
        }
    }

    byte[] get(String peer, int number) {
        return of(peer).get(number);
    }

    void put(String peer, int number, byte[] item) throws Exception {
        Files.write(file(peer, number).toPath(),
                ByteBuffer.allocate(Ratchet.DIGEST + item.length).put(Ratchet.digest(item)).put(item).array());
        of(peer).put(number, item);
    }

    /** Forgets items up to this number. */
    void drop(String peer, int upTo) {
        for (Integer number : of(peer).headMap(upTo, true).keySet().toArray(new Integer[0])) {
            of(peer).remove(number);
            file(peer, number).delete();
        }
    }

    void clear(String peer) {
        drop(peer, Integer.MAX_VALUE);
    }
}
