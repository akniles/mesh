package mesh.direct;

import android.content.ContentValues;
import android.content.Context;
import android.content.SharedPreferences;
import android.database.Cursor;
import android.database.sqlite.SQLiteDatabase;
import android.database.sqlite.SQLiteOpenHelper;
import android.os.SystemClock;
import org.json.JSONArray;
import org.json.JSONObject;

import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.util.UUID;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.TimeUnit;
import javax.net.ssl.HttpsURLConnection;

/**
 * The field test build sends its log to the organizer's server (messenger/field-test/).
 * The address and the code are built in, so it works from the first start; the
 * user can turn it off. Events wait in a database while there is no network.
 */
final class FieldLogs {
    private static final int BATCH = 100; // the server takes no more at once
    private static final int KEEP = 50_000; // events that wait; older ones are lost, and the report says so
    private static final int TIMEOUT_MS = 4_000;
    private static final int FIRST_UPLOAD_S = 2, UPLOAD_EVERY_S = 5;

    private static FieldLogs instance;
    static synchronized FieldLogs get(Context context) {
        if (instance == null) instance = new FieldLogs(context.getApplicationContext());
        return instance;
    }

    private final ScheduledExecutorService io = Executors.newSingleThreadScheduledExecutor();
    private final SharedPreferences settings;
    private final SQLiteOpenHelper db;
    private final String device, session = UUID.randomUUID().toString();
    private volatile String endpoint;
    private String code;
    private volatile String status = "ожидание подключения";

    private FieldLogs(Context context) {
        settings = context.getSharedPreferences("field-diagnostics", Context.MODE_PRIVATE);
        endpoint = settings.getString("endpoint", builtIn(context, "mesh_field_endpoint"));
        code = settings.getString("code", builtIn(context, "mesh_field_code"));
        device = settings.getString("device", UUID.randomUUID().toString());
        settings.edit().putString("device", device).apply();
        db = new SQLiteOpenHelper(context, "field-diagnostics.db", null, 1) {
            @Override public void onCreate(SQLiteDatabase d) {
                d.execSQL("CREATE TABLE events (id INTEGER PRIMARY KEY AUTOINCREMENT, wall INTEGER NOT NULL,"
                        + " mono INTEGER NOT NULL, session TEXT NOT NULL, event TEXT NOT NULL)");
            }
            @Override public void onUpgrade(SQLiteDatabase d, int oldVersion, int newVersion) {
                throw new IllegalStateException("Unknown diagnostics database version");
            }
        };
        io.scheduleWithFixedDelay(this::flushAll, FIRST_UPLOAD_S, UPLOAD_EVERY_S, TimeUnit.SECONDS);
    }

    /** A value that build-field.sh put into the package, or "". */
    static String builtIn(Context context, String name) {
        int id = context.getResources().getIdentifier(name, "string", context.getPackageName());
        return id == 0 ? "" : context.getString(id);
    }

    static boolean validEndpoint(String url) {
        try {
            URI u = URI.create(url);
            return "https".equals(u.getScheme()) && u.getHost() != null && u.getUserInfo() == null
                    && u.getQuery() == null && u.getFragment() == null && "/mesh/logs".equals(u.getRawPath());
        } catch (IllegalArgumentException ex) { return false; }
    }

    String endpoint() { return endpoint; }
    String status() { return "Телефон " + device.substring(0, 8) + " · "
            + (endpoint.isEmpty() ? "выключено" : status); }

    void configure(String address, String token) {
        io.execute(() -> {
            try {
                if (!address.equals(endpoint) || !token.equals(code))
                    db.getWritableDatabase().delete("events", null, null);
                if (!settings.edit().putString("endpoint", address).putString("code", token).commit()) {
                    status = "не удалось сохранить настройки"; return;
                }
                code = token;
                endpoint = address;
                status = "ожидание подключения";
                if (!address.isEmpty()) insert("DIAGNOSTICS_ENABLED", System.currentTimeMillis(), SystemClock.elapsedRealtime());
            } catch (RuntimeException e) { status = "локальная ошибка журнала"; }
        });
    }

    void event(String event) {
        long wall = System.currentTimeMillis(), mono = SystemClock.elapsedRealtime();
        io.execute(() -> {
            if (endpoint.isEmpty()) return;
            try { insert(event, wall, mono); }
            catch (RuntimeException e) { status = "локальная ошибка журнала"; }
        });
    }

    private void insert(String event, long wall, long mono) {
        ContentValues row = new ContentValues();
        row.put("wall", wall); row.put("mono", mono); row.put("session", session); row.put("event", event);
        SQLiteDatabase d = db.getWritableDatabase();
        d.insertOrThrow("events", null, row);
        d.execSQL("DELETE FROM events WHERE id <= (SELECT MAX(id)-" + KEEP + " FROM events)");
    }

    private void flushAll() {
        while (flush()) { /* more is waiting */ }
    }

    /** Sends one batch. True if it was full and arrived. */
    private boolean flush() {
        if (endpoint.isEmpty()) return false;
        HttpsURLConnection http = null;
        try {
            SQLiteDatabase d = db.getWritableDatabase();
            JSONArray events = new JSONArray();
            long last = 0;
            try (Cursor c = d.rawQuery("SELECT id,wall,mono,session,event FROM events ORDER BY id LIMIT " + BATCH, null)) {
                while (c.moveToNext()) {
                    last = c.getLong(0);
                    events.put(new JSONObject().put("id", last).put("wall", c.getLong(1)).put("mono", c.getLong(2))
                            .put("session", c.getString(3)).put("event", c.getString(4)));
                }
            }
            if (last == 0) return false;
            byte[] body = new JSONObject().put("device", device).put("events", events).toString().getBytes(StandardCharsets.UTF_8);
            http = (HttpsURLConnection) URI.create(endpoint).toURL().openConnection();
            http.setInstanceFollowRedirects(false);
            http.setConnectTimeout(TIMEOUT_MS);
            http.setReadTimeout(TIMEOUT_MS);
            http.setRequestMethod("POST");
            http.setRequestProperty("Authorization", "Bearer " + code);
            http.setRequestProperty("Content-Type", "application/json");
            http.setDoOutput(true);
            http.setFixedLengthStreamingMode(body.length);
            try (java.io.OutputStream out = http.getOutputStream()) { out.write(body); }
            int result = http.getResponseCode();
            if (result == 204) {
                d.delete("events", "id <= ?", new String[]{Long.toString(last)});
                status = "логи отправлены";
                return events.length() == BATCH;
            } else status = "сервер ответил " + result + " · повторим";
        } catch (Exception ex) {
            status = "нет связи с журналом · повторим";
        } finally {
            if (http != null) http.disconnect();
        }
        return false;
    }
}
