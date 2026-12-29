package mesh.direct;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.util.regex.Pattern;
import mesh.core.Vault;

/** What version 0.6 and older left on the disk, unencrypted. This version cannot use it. */
final class OldProfile {
    private static final Pattern FILES = Pattern.compile(
            ".*\\.(chat|tmp|bad)|(group|channel|channels-hosted|mailboxes|peer-relay)-.*|events\\.txt");

    private OldProfile() {
    }

    /** Only after the user agreed. */
    static void delete(File dir) throws IOException {
        if (!Vault.isOldProfile(dir)) {
            throw new IOException("Not an old profile");
        }
        deleteAll(dir.listFiles((d, name) -> FILES.matcher(name).matches()));
        deleteAll(new File(dir, MediaFiles.DIRECTORY).listFiles());
        Vault.forgetOldProfile(dir);
    }

    private static void deleteAll(File[] files) throws IOException {
        for (File f : files == null ? new File[0] : files) {
            Files.deleteIfExists(f.toPath());
        }
    }
}
