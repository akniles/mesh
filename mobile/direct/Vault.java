package mesh.direct;

import java.io.BufferedOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.security.GeneralSecurityException;
import java.util.regex.Pattern;

/**
 * Encrypts everything the app keeps on disk: keys, conversations, pictures,
 * the log. What it protects from and what it does not is in SECURITY.md.
 *
 * All files are encrypted with one random key, AES-256-GCM. The key itself is
 * in the file `vault.key`, wrapped by the operating system (KeyProtector), so
 * a copy of the directory is useless on another device.
 */
final class Vault {
    static final String KEY_FILE = "vault.key";
    /** What version 0.6 and older kept, unencrypted. The profile is not here: see deleteOldProfile. */
    private static final Pattern OLD_FILES = Pattern.compile(
            ".*\\.(chat|tmp|bad)|(group|channel|channels-hosted|mailboxes|peer-relay)-.*|events\\.txt");

    /** Wraps the file key with a key that the operating system keeps. */
    interface KeyProtector {
        byte[] wrap(byte[] key) throws Exception;

        byte[] unwrap(byte[] wrapped) throws Exception;
    }

    /** For systems without a protected key store, and for tests: the key lies next to the files. */
    static final KeyProtector UNPROTECTED = new KeyProtector() {
        public byte[] wrap(byte[] key) {
            return key;
        }

        public byte[] unwrap(byte[] wrapped) {
            return wrapped;
        }
    };

    /** The directory has a profile written by version 0.6 or older, which this version cannot use. */
    static final class OldProfile extends IOException {
        OldProfile() {
            super("Профиль от старой версии Mesh");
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
        if (new File(dir, Chat.PROFILE_FILE).exists()) {
            throw new OldProfile();
        }
        byte[] key = Identity.random(Aead.KEY);
        replace(file, protector.wrap(key));
        return new Vault(key);
    }

    /** Deletes what version 0.6 or older left, unencrypted. Only after the user agreed. */
    static void deleteOldProfile(File dir) throws IOException {
        if (new File(dir, KEY_FILE).exists()) {
            throw new IOException("Not an old profile");
        }
        File[] files = dir.listFiles((d, name) -> OLD_FILES.matcher(name).matches());
        for (File f : files == null ? new File[0] : files) {
            Files.deleteIfExists(f.toPath());
        }
        File[] pictures = new File(dir, MediaFiles.DIRECTORY).listFiles();
        for (File f : pictures == null ? new File[0] : pictures) {
            Files.deleteIfExists(f.toPath());
        }
        Files.deleteIfExists(new File(dir, Chat.PROFILE_FILE).toPath()); // last: while it is here, we ask again
    }

    // ---- Bytes ------------------------------------------------------------------------------

    /** `place` is where the bytes belong. They cannot be read back as if they were from another place. */
    byte[] seal(String place, byte[] plain) throws IOException {
        try {
            return Aead.seal(key, plain, Identity.utf(place));
        } catch (GeneralSecurityException e) {
            throw new IOException("Cannot encrypt", e);
        }
    }

    byte[] open(String place, byte[] sealed) throws IOException {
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
