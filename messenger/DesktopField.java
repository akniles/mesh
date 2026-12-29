package mesh.direct;

import java.io.*;
import java.net.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.security.KeyStore;
import java.security.cert.Certificate;
import java.security.cert.CertificateFactory;
import java.util.*;
import java.util.concurrent.*;
import javax.net.ssl.*;

/**
 * The same as FieldLogs, for Windows: sends the log to the organizer's server
 * from the first start until the user turns it off. Events that wait for the
 * network are lines of `field-events.log`; the rest is in `field-diagnostics.properties`.
 */
final class DesktopField {
    private static final int BATCH = 100; // the server takes no more at once
    private static final int KEEP = 50_000; // events that wait; older ones are lost, and the report says so
    private static final int TIMEOUT_MS = 4_000;
    private static final int FIRST_UPLOAD_S = 2, UPLOAD_EVERY_S = 5;
    private static final String ID = "{\"id\":";
    private static final String URL_FILE = "mesh-field-url.txt", CODE_FILE = "mesh-field-code.txt", CA_FILE = "/mesh-field-ca.pem";

    private static final long started = System.nanoTime();
    private final String session = UUID.randomUUID().toString();
    private final ScheduledExecutorService io = worker("mesh-field-upload");
    private final ScheduledExecutorService network = worker("mesh-field-network");
    private final Path state, events;
    private final URL endpoint;
    private final SSLSocketFactory tls;
    private final ArrayDeque<String> pending = new ArrayDeque<>(); // the same as in the file
    private final String device;
    private long serial;
    private String code;
    private volatile String status = "ожидание подключения";

    static boolean included() { return !BuildInfo.read(URL_FILE, "").isEmpty(); }

    static String builtInCode() { return BuildInfo.read(CODE_FILE, ""); }

    DesktopField(File dir) throws Exception {
        state = dir.toPath().resolve("field-diagnostics.properties");
        events = dir.toPath().resolve("field-events.log");
        endpoint = new URL(BuildInfo.read(URL_FILE, ""));
        try (InputStream ca = DesktopField.class.getResourceAsStream(CA_FILE)) {
            if (!"https".equals(endpoint.getProtocol()) || !"/mesh/logs".equals(endpoint.getPath()))
                throw new IOException("Invalid field-test endpoint");
            Certificate certificate = CertificateFactory.getInstance("X.509").generateCertificate(ca);
            KeyStore anchors = KeyStore.getInstance(KeyStore.getDefaultType());
            anchors.load(null, null);
            anchors.setCertificateEntry("field", certificate);
            TrustManagerFactory trust = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm());
            trust.init(anchors);
            SSLContext context = SSLContext.getInstance("TLS");
            context.init(null, trust.getTrustManagers(), null);
            tls = context.getSocketFactory();
        }
        Properties data = new Properties();
        if (Files.exists(state)) try (InputStream in = Files.newInputStream(state)) { data.load(in); }
        device = data.getProperty("device", UUID.randomUUID().toString());
        code = data.getProperty("code", builtInCode());
        serial = Long.parseLong(data.getProperty("serial", "0"));
        long uploaded = Long.parseLong(data.getProperty("uploaded", "0"));
        if (Files.exists(events)) for (String line : Files.readAllLines(events, StandardCharsets.UTF_8)) {
            if (!line.startsWith(ID) || !line.endsWith("}")) continue; // we were stopped while writing it
            serial = Math.max(serial, idOf(line));
            if (idOf(line) > uploaded) pending.add(line);
        }
        Files.write(events, pending, StandardCharsets.UTF_8);
        persist();
        io.scheduleWithFixedDelay(this::flushAll, FIRST_UPLOAD_S, UPLOAD_EVERY_S, TimeUnit.SECONDS);
    }

    private static ScheduledExecutorService worker(String name) {
        return Executors.newSingleThreadScheduledExecutor(r -> {
            Thread t = new Thread(r, name);
            t.setDaemon(true);
            return t;
        });
    }

    private static long idOf(String line) { return Long.parseLong(line.substring(ID.length(), line.indexOf(','))); }

    /** What the report shows about this computer. */
    void describeDevice() {
        event(("DEVICE " + System.getProperty("os.name") + " " + System.getProperty("os.version")).replaceAll("[^A-Za-z0-9 ._-]", "_"));
        event("KEYS " + (WindowsKeys.available() ? "dpapi" : "unprotected"));
    }

    void monitor(Chat chat) {
        network.scheduleWithFixedDelay(() -> {
            try {
                List<String> signature = new ArrayList<>();
                Enumeration<NetworkInterface> all = NetworkInterface.getNetworkInterfaces();
                if (all != null) while (all.hasMoreElements()) {
                    NetworkInterface nic = all.nextElement();
                    if (!nic.isUp() || nic.isLoopback()) continue;
                    for (InetAddress ip : Collections.list(nic.getInetAddresses()))
                        if (!ip.isLoopbackAddress() && !ip.isLinkLocalAddress())
                            signature.add(nic.getName() + "/" + ip.getHostAddress());
                }
                Collections.sort(signature);
                // Local route selection only: connect a UDP socket without sending a datagram.
                try (DatagramSocket probe = new DatagramSocket()) {
                    probe.connect(InetAddress.getByName(endpoint.getHost()), endpoint.getPort());
                    InetAddress ip = probe.getLocalAddress();
                    if (ip != null && !ip.isAnyLocalAddress()) signature.add("route/" + ip.getHostAddress());
                } catch (IOException | UncheckedIOException ignored) { }
                // Compare addresses locally; the log only receives OTHER or OFFLINE.
                chat.network(signature.isEmpty() ? "OFFLINE" : "OTHER", signature);
            } catch (SocketException ignored) { }
        }, 0, 1, TimeUnit.SECONDS);
    }

    void stopMonitoring() { network.shutdownNow(); }

    synchronized String status() {
        return "ПК " + device.substring(0, 8) + " · " + (code.isEmpty() ? "выключено" : status);
    }

    synchronized void configure(String next, String networkType) throws IOException {
        String old = code;
        code = next;
        try {
            persist();
        } catch (IOException ex) {
            code = old;
            throw ex;
        }
        if (!next.equals(old)) forgetWaiting();
        if (!code.isEmpty()) { append("DIAGNOSTICS_ENABLED"); append("NETWORK " + networkType); }
        status = "ожидание подключения";
    }

    synchronized void event(String event) {
        if (code.isEmpty()) return;
        try { append(event); }
        catch (IOException ex) { status = "локальная ошибка журнала"; }
    }

    private void append(String event) throws IOException {
        String line = ID + ++serial + ",\"wall\":" + System.currentTimeMillis() + ",\"mono\":"
                + TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - started)
                + ",\"session\":\"" + session + "\",\"event\":\"" + event.replace("\\", "\\\\").replace("\"", "\\\"") + "\"}";
        pending.add(line);
        if (pending.size() > KEEP) pending.removeFirst();
        Files.write(events, Collections.singletonList(line), StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.APPEND);
    }

    private void forgetWaiting() throws IOException {
        pending.clear();
        persist();
        Files.write(events, new byte[0]);
    }

    private void persist() throws IOException {
        Properties data = new Properties();
        data.setProperty("device", device);
        data.setProperty("code", code);
        data.setProperty("serial", Long.toString(serial));
        data.setProperty("uploaded", Long.toString(pending.isEmpty() ? serial : idOf(pending.getFirst()) - 1));
        Path part = state.resolveSibling(state.getFileName() + ".tmp");
        try (FileOutputStream stream = new FileOutputStream(part.toFile())) { data.store(stream, null); }
        Files.move(part, state, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
    }

    private void flushAll() {
        while (flush()) { /* more is waiting */ }
    }

    /** Sends one batch. True if it was full and arrived. */
    private boolean flush() {
        List<String> batch;
        String token;
        synchronized (this) {
            if (code.isEmpty() || pending.isEmpty()) return false;
            token = code;
            batch = new ArrayList<>();
            for (String line : pending) {
                if (batch.size() == BATCH) break;
                batch.add(line);
            }
        }
        HttpsURLConnection http = null;
        try {
            byte[] body = ("{\"device\":\"" + device + "\",\"events\":[" + String.join(",", batch) + "]}")
                    .getBytes(StandardCharsets.UTF_8);
            http = (HttpsURLConnection) endpoint.openConnection();
            http.setSSLSocketFactory(tls);
            http.setInstanceFollowRedirects(false);
            http.setConnectTimeout(TIMEOUT_MS);
            http.setReadTimeout(TIMEOUT_MS);
            http.setRequestMethod("POST");
            http.setRequestProperty("Authorization", "Bearer " + token);
            http.setRequestProperty("Content-Type", "application/json");
            http.setDoOutput(true);
            http.setFixedLengthStreamingMode(body.length);
            try (OutputStream out = http.getOutputStream()) { out.write(body); }
            int result = http.getResponseCode();
            if (result == 204) {
                synchronized (this) {
                    long last = idOf(batch.get(batch.size() - 1));
                    while (!pending.isEmpty() && idOf(pending.getFirst()) <= last) pending.removeFirst();
                    if (pending.isEmpty()) forgetWaiting();
                    else persist();
                }
                status = "логи отправлены";
                return batch.size() == BATCH;
            } else status = "сервер ответил " + result + " · повторим";
        } catch (IOException | RuntimeException ex) {
            status = "нет связи с журналом · повторим";
        } finally {
            if (http != null) http.disconnect();
        }
        return false;
    }
}
