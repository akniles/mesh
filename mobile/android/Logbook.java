package chat.mesh.gesh;

import java.io.*;
import java.net.Socket;
import java.nio.charset.StandardCharsets;
import java.util.*;
import org.json.*;

final class Logbook {
    final String room;
    private final Map<String, JSONObject> items = new HashMap<>();
    private static final int LIMIT = 60;

    Logbook(String room, String saved) {
        this.room = room;
        if (!saved.isEmpty()) merge(saved);
    }

    synchronized List<JSONObject> all() {
        List<JSONObject> list = new ArrayList<>(items.values());
        list.sort((a,b) -> {
            int cmp = Long.compare(a.optLong("at"), b.optLong("at"));
            return cmp != 0 ? cmp : a.optString("id").compareTo(b.optString("id"));
        });
        return list;
    }

    synchronized void add(String author, String name, String text) {
        try {
            insert(new JSONObject().put("id", UUID.randomUUID().toString())
                    .put("name",name).put("author",author).put("text",text)
                    .put("at",System.currentTimeMillis()));
        } catch (JSONException bad) { throw new IllegalArgumentException(bad); }
    }

    synchronized void insert(JSONObject m) throws JSONException {
        String id = m.getString("id").toLowerCase(Locale.ROOT);
        String text = m.getString("text");
        String name = m.getString("name");
        String author = m.getString("author");
        long at = m.getLong("at");
        if (items.containsKey(id) || id.length()!=36 || !UUID.fromString(id).toString().equals(id)) return;
        if (!author.matches("[0-9a-f]{8}") || text.length()>280 || name.length()>24) return;
        if (name.trim().isEmpty() || text.trim().isEmpty() || at<=0 || at>System.currentTimeMillis()+300000) return;
        items.put(id,new JSONObject().put("id",id).put("text",text).put("at",at)
                .put("author",author).put("name",name));
        if (items.size()>LIMIT) items.remove(all().get(0).getString("id"));
    }

    synchronized String snapshot() {
        try {
            return new JSONObject().put("room",room).put("messages",new JSONArray(all())).toString();
        } catch (JSONException bad) { throw new IllegalStateException(bad); }
    }

    private synchronized boolean merge(String raw) {
        try {
            JSONObject data = new JSONObject(raw);
            if (!room.equals(data.getString("room"))) return false;
            JSONArray batch = data.getJSONArray("messages");
            if (batch.length()>LIMIT) return false;
            for (int i=0; i<batch.length(); i++) insert(batch.getJSONObject(i));
            return true;
        } catch (JSONException | IllegalArgumentException bad) { return false; }
    }

    boolean exchange(Socket socket) {
        try (Socket s = socket) {
            s.setSoTimeout(3500);
            s.getOutputStream().write((snapshot()+"\n").getBytes(StandardCharsets.UTF_8));
            InputStream in = new BufferedInputStream(s.getInputStream());
            ByteArrayOutputStream bytes = new ByteArrayOutputStream();
            while (bytes.size()<262144) {
                int next = in.read();
                if (next<0) return false;
                if (next=='\n') return merge(bytes.toString("UTF-8"));
                bytes.write(next);
            }
        } catch (IOException ignored) { }
        return false;
    }
}
