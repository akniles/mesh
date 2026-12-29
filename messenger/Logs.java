package mesh.direct;

import android.content.ContentProvider;
import android.content.ContentValues;
import android.content.Context;
import android.database.Cursor;
import android.database.MatrixCursor;
import android.net.Uri;
import android.os.ParcelFileDescriptor;
import android.provider.OpenableColumns;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.UUID;

public final class Logs extends ContentProvider {
    private static final String NAME = "mesh-log.txt";
    private static final String[] COLUMNS = {OpenableColumns.DISPLAY_NAME, OpenableColumns.SIZE};

    // Each grant identifies one snapshot, never a later export. No caller-supplied paths.
    static synchronized Uri export(Context context, String text) throws IOException {
        File dir = new File(context.getCacheDir(), "diagnostics");
        if (!dir.isDirectory() && !dir.mkdir()) throw new IOException();
        File[] old = dir.listFiles();
        if (old != null) for (File f : old) if (!f.delete()) throw new IOException();
        File file = new File(dir, UUID.randomUUID().toString());
        try (FileOutputStream stream = new FileOutputStream(file)) {
            stream.write(text.getBytes(StandardCharsets.UTF_8));
        }
        return uri(context, file);
    }

    private static Uri uri(Context context, File file) {
        return Uri.parse("content://" + context.getPackageName() + ".logs/" + file.getName() + "/" + NAME);
    }

    private File snapshot(Uri requested) {
        File[] files = new File(getContext().getCacheDir(), "diagnostics").listFiles();
        if (files == null || files.length != 1 || !uri(getContext(), files[0]).equals(requested)) return null;
        return files[0];
    }

    @Override public boolean onCreate() { return true; }
    @Override public String getType(Uri uri) {
        synchronized (Logs.class) { return snapshot(uri) == null ? null : "text/plain"; }
    }
    @Override public ParcelFileDescriptor openFile(Uri uri, String mode) throws FileNotFoundException {
        synchronized (Logs.class) {
            File file = snapshot(uri);
            if (file == null || !"r".equals(mode)) throw new FileNotFoundException();
            return ParcelFileDescriptor.open(file, ParcelFileDescriptor.MODE_READ_ONLY);
        }
    }
    @Override public Cursor query(Uri uri, String[] projection, String selection, String[] args, String order) {
        synchronized (Logs.class) {
            File file = snapshot(uri);
            if (file == null) return null;
            String[] columns = projection == null ? COLUMNS : projection;
            MatrixCursor cursor = new MatrixCursor(columns, 1);
            MatrixCursor.RowBuilder row = cursor.newRow();
            for (String column : columns) {
                if (OpenableColumns.DISPLAY_NAME.equals(column)) row.add(NAME);
                else if (OpenableColumns.SIZE.equals(column)) row.add(file.length());
                else row.add(null);
            }
            return cursor;
        }
    }
    @Override public Uri insert(Uri u, ContentValues v) { throw new UnsupportedOperationException(); }
    @Override public int update(Uri u, ContentValues v, String s, String[] a) { throw new UnsupportedOperationException(); }
    @Override public int delete(Uri u, String s, String[] a) { throw new UnsupportedOperationException(); }
}
