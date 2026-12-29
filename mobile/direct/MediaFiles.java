package mesh.direct;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.util.Arrays;
import mesh.core.Aead;
import mesh.core.Identity;
import mesh.core.ProfileFiles;
import mesh.core.Vault;

/**
 * Pictures on disk, one file per picture, named by its author and the
 * sender's random media id. Conversation files keep only the header and the
 * offsets; the bytes are here, written part by part as they arrive and read
 * part by part when we send them.
 *
 * Each part is encrypted by itself (see Vault), so a file is a row of blocks:
 * every block but the last one holds Content.MEDIA_PART bytes of the picture.
 */
final class MediaFiles {
    private static final int BLOCK = Content.MEDIA_PART + Aead.OVERHEAD;

    static final String DIRECTORY = "media";

    private final File dir;
    private final Vault vault;

    MediaFiles(ProfileFiles files) {
        this.dir = files.file(DIRECTORY);
        this.vault = files.vault;
    }

    File file(String author, byte[] mediaId) {
        return new File(dir, author + "-" + Identity.b64(mediaId));
    }

    /** Deletes the pictures of someone we do not know any more. */
    void forget(String author) throws IOException {
        File[] files = dir.listFiles((d, name) -> name.startsWith(author + "-"));
        for (File f : files == null ? new File[0] : files) {
            Files.deleteIfExists(f.toPath());
        }
    }

    /** Bytes we have of a picture; equal to its total size once it is complete. */
    long have(String author, byte[] mediaId) {
        long length = file(author, mediaId).length();
        return length / BLOCK * Content.MEDIA_PART + Math.max(0, length % BLOCK - Aead.OVERHEAD);
    }

    /** A whole picture, for the screen. */
    byte[] read(File file) throws IOException {
        byte[] sealed = Files.readAllBytes(file.toPath());
        ByteArrayOutputStream picture = new ByteArrayOutputStream();
        for (int at = 0; at < sealed.length; at += BLOCK) {
            byte[] block = Arrays.copyOfRange(sealed, at, Math.min(sealed.length, at + BLOCK));
            picture.write(vault.open(place(file, at / BLOCK), block));
        }
        return picture.toByteArray();
    }

    /** Our own picture, whole. */
    void save(String author, byte[] mediaId, byte[] bytes) throws IOException {
        Files.createDirectories(dir.toPath());
        File file = file(author, mediaId);
        ByteArrayOutputStream sealed = new ByteArrayOutputStream();
        for (int at = 0; at < bytes.length; at += Content.MEDIA_PART) {
            byte[] part = Arrays.copyOfRange(bytes, at, Math.min(bytes.length, at + Content.MEDIA_PART));
            sealed.write(vault.seal(place(file, at / Content.MEDIA_PART), part));
        }
        File tmp = new File(dir, "new.tmp");
        Files.write(tmp.toPath(), sealed.toByteArray());
        Files.move(tmp.toPath(), file.toPath(), StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
    }

    /**
     * One data part of someone's picture. Parts come in order; a repeated part
     * is written again harmlessly. A part after a gap (the file was lost) is
     * skipped: the picture stays incomplete, but the conversation goes on.
     */
    void write(String author, Content part) throws IOException {
        if (part.data == null) {
            throw new IOException("Media part without data");
        }
        Files.createDirectories(dir.toPath());
        File file = file(author, part.mediaId);
        long number = part.offset / Content.MEDIA_PART;
        try (RandomAccessFile f = new RandomAccessFile(file, "rw")) {
            if (part.offset % Content.MEDIA_PART != 0 || number * BLOCK > f.length()) {
                return;
            }
            f.seek(number * BLOCK);
            f.write(vault.seal(place(file, number), Arrays.copyOf(part.data, part.length)));
            f.getFD().sync();
        }
    }

    /** Fills in the data of a part we are about to send. */
    Content withData(String author, Content part) throws IOException {
        File file = file(author, part.mediaId);
        long number = part.offset / Content.MEDIA_PART;
        byte[] sealed = new byte[part.length + Aead.OVERHEAD];
        try (RandomAccessFile f = new RandomAccessFile(file, "r")) {
            f.seek(number * BLOCK);
            f.readFully(sealed);
        }
        Content copy = Content.mediaData(part.mediaId, part.offset, part.length);
        copy.data = vault.open(place(file, number), sealed);
        return copy;
    }

    private static String place(File file, long block) {
        return DIRECTORY + "/" + file.getName() + "/" + block;
    }
}
