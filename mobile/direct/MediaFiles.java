package mesh.direct;

import java.io.File;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;

/**
 * Pictures on disk, one file per picture, named by its author and the
 * sender's random media id. Conversation files keep only the header and the
 * offsets; the bytes are here, written part by part as they arrive and read
 * part by part when we send them.
 */
final class MediaFiles {
    private final File dir;

    MediaFiles(File root) {
        this.dir = new File(root, "media");
    }

    File file(String author, byte[] mediaId) {
        return new File(dir, author + "-" + Identity.b64(mediaId));
    }

    /** Bytes we have of a picture; equal to its total size once it is complete. */
    long have(String author, byte[] mediaId) {
        return file(author, mediaId).length();
    }

    /** Our own picture, whole. */
    void save(String author, byte[] mediaId, byte[] bytes) throws IOException {
        Files.createDirectories(dir.toPath());
        File tmp = new File(dir, "new.tmp");
        Files.write(tmp.toPath(), bytes);
        Files.move(tmp.toPath(), file(author, mediaId).toPath(), StandardCopyOption.REPLACE_EXISTING,
                StandardCopyOption.ATOMIC_MOVE);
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
        try (RandomAccessFile f = new RandomAccessFile(file(author, part.mediaId), "rw")) {
            if (part.offset > f.length()) {
                return;
            }
            f.seek(part.offset);
            f.write(part.data, 0, part.length);
            f.getFD().sync();
        }
    }

    /** Fills in the data of a part we are about to send. */
    Content withData(String author, Content part) throws IOException {
        byte[] data = new byte[part.length];
        try (RandomAccessFile f = new RandomAccessFile(file(author, part.mediaId), "r")) {
            f.seek(part.offset);
            f.readFully(data);
        }
        Content copy = Content.mediaData(part.mediaId, part.offset, part.length);
        copy.data = data;
        return copy;
    }
}
