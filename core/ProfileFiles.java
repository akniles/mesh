package mesh.core;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * The files in the profile directory, those of the core and those of the app.
 * All are encrypted (see Vault), and each starts with the number of its format.
 *
 * A file we cannot read is never overwritten: a later version may be able to
 * read it.
 */
public final class ProfileFiles {
    /**
     * A version that changes the format of any file raises this number and
     * keeps reading every earlier format that was released: ACCEPTANCE.md,
     * "Keeping history through updates". Format 1 was never released.
     */
    private static final int FORMAT = 2;
    private static final String UNFINISHED = ".tmp"; // see Vault

    public interface Writer {
        void save(DataOutputStream d) throws IOException;
    }

    public final File root;
    public final Vault vault;
    private final Set<String> unreadable = new HashSet<>();

    ProfileFiles(File root, Vault.KeyProtector protector) throws Exception {
        this.root = root;
        Files.createDirectories(root.toPath());
        vault = Vault.open(root, protector);
    }

    public File file(String name) {
        return new File(root, name);
    }

    public boolean has(String name) {
        return file(name).isFile();
    }

    /** The files with this beginning and this end. */
    public List<String> names(String prefix, String suffix) throws IOException {
        String[] found = root.list((dir, name) -> name.startsWith(prefix) && name.endsWith(suffix) && !name.endsWith(UNFINISHED));
        if (found == null) {
            throw new IOException("Cannot list " + root);
        }
        List<String> out = new ArrayList<>();
        for (String name : found) {
            out.add(name);
        }
        return out;
    }

    public DataInputStream read(String name) throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(vault.read(file(name))));
        int format = d.readUnsignedShort();
        if (format != FORMAT) {
            throw new IOException(name + " has format " + format);
        }
        return d;
    }

    public void write(String name, Writer w) throws IOException {
        if (isUnreadable(name)) {
            throw new IOException("Not overwriting " + name + ": a later version may be able to read it");
        }
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        DataOutputStream d = new DataOutputStream(bytes);
        d.writeShort(FORMAT);
        w.save(d);
        vault.write(file(name), bytes.toByteArray());
    }

    public void delete(String name) throws IOException {
        Files.deleteIfExists(file(name).toPath());
    }

    /** Reading this file failed: from now on it is not written either. */
    public void markUnreadable(String name) {
        unreadable.add(name);
    }

    public boolean isUnreadable(String name) {
        return unreadable.contains(name);
    }

    public int unreadableCount() {
        return unreadable.size();
    }
}
