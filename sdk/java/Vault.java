package mesh.core;

import java.io.BufferedOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.security.GeneralSecurityException;

/**
 * Encrypts everything the app keeps on disk: keys, conversations, pictures,
 * the log. How well this protects them depends on the KeyProtector of the app.
 *
 * All files are encrypted with one random key, AES-256-GCM. The key itself is
 * in the file `vault.key`, wrapped by the operating system (KeyProtector), so
 * a copy of the directory is useless on another device.
 */
public final class Vault {
    private static final String KEY_FILE = "vault.key";

    /** Wraps the file key with a key that the operating system keeps. */
    public interface KeyProtector {
        byte[] wrap(byte[] key) throws Exception;

        byte[] unwrap(byte[] wrapped) throws Exception;
    }

    /** For systems without a protected key store, and for tests: the key lies next to the files. */
    public static final KeyProtector UNPROTECTED = new KeyProtector() {
        public byte[] wrap(byte[] key) {
            return key;
        }

        public byte[] unwrap(byte[] wrapped) {
            return wrapped;
        }
    };

    /** The directory has a profile written by version 0.6 or older, which this version cannot use. */
    public static final class OldProfile extends IOException {
        OldProfile() {
            super("A profile of an old version");
        }
    }

    private final byte[] key;

    private Vault(byte[] key) {
        this.key = key;
    }

    static Vault open(File dir, KeyProtector protector) throws Exception {
        File file = new File(dir, KEY_FILE);
        if (file.isFile()) {
            // If this fails, the error goes up to the screen. A new key here would make all files unreadable for good.
            return new Vault(protector.unwrap(Files.readAllBytes(file.toPath())));
        }
        if (isOldProfile(dir)) {
            throw new OldProfile();
        }
        byte[] key = Identity.random(Aead.KEY);
        replace(file, protector.wrap(key));
        return new Vault(key);
    }

    /** The directory has a profile without a key: it was written before files were encrypted. */
    public static boolean isOldProfile(File dir) {
        return !new File(dir, KEY_FILE).exists() && new File(dir, Node.PROFILE_FILE).exists();
    }

    /** The last step of deleting an old profile: while this file is here, the user is asked again. */
    public static void forgetOldProfile(File dir) throws IOException {
        if (isOldProfile(dir)) {
            Files.delete(new File(dir, Node.PROFILE_FILE).toPath());
        }
    }

    // ---- Bytes ------------------------------------------------------------------------------

    /** `place` is where the bytes belong. They cannot be read back as if they were from another place. */
    public byte[] seal(String place, byte[] plain) throws IOException {
        try {
            return Aead.seal(key, plain, Identity.utf(place));
        } catch (GeneralSecurityException e) {
            throw new IOException("Cannot encrypt", e);
        }
    }

    public byte[] open(String place, byte[] sealed) throws IOException {
        try {
            return Aead.open(key, sealed, Identity.utf(place));
        } catch (GeneralSecurityException e) {
            throw new IOException("Damaged file", e);
        }
    }

    // ---- Files --------------------------------------------------------------------------------

    byte[] read(File file) throws IOException {
        return open(file.getName(), Files.readAllBytes(file.toPath()));
    }

    /** Either the old content or the new one survives a crash. */
    void write(File file, byte[] plain) throws IOException {
        replace(file, seal(file.getName(), plain));
    }

    private static void replace(File file, byte[] bytes) throws IOException {
        File tmp = new File(file.getParentFile(), file.getName() + ".tmp");
        try (FileOutputStream s = new FileOutputStream(tmp); BufferedOutputStream out = new BufferedOutputStream(s)) {
            out.write(bytes);
            out.flush();
            s.getFD().sync();
        }
        Files.move(tmp.toPath(), file.toPath(), StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
    }
}
