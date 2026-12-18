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

final class DesktopField {
    private static final long started = System.nanoTime();
    private final String session = UUID.randomUUID().toString();
    private final ScheduledExecutorService io = worker("mesh-field-upload");
    private final ScheduledExecutorService network = worker("mesh-field-network");
    private final Path state;
    private final URL endpoint;
    private final SSLSocketFactory tls;
    private final List<String> pending = new ArrayList<>();
    private final String device;
    private long serial;
    private String code;
    private volatile String status = "ожидание подключения";

    static boolean included() { return DesktopField.class.getResource("/mesh-field-url.txt") != null; }

    DesktopField(File dir) throws Exception {
        state = dir.toPath().resolve("field-diagnostics.properties");
        try (InputStream url = DesktopField.class.getResourceAsStream("/mesh-field-url.txt");
             InputStream ca = DesktopField.class.getResourceAsStream("/mesh-field-ca.pem")) {
            endpoint = new URL(new BufferedReader(new InputStreamReader(url, StandardCharsets.US_ASCII)).readLine());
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
        code = data.getProperty("code", "");
        serial = Long.parseLong(data.getProperty("serial", "0"));
        int n = Math.min(5000, Integer.parseInt(data.getProperty("size", "0")));
        for (int i = 0; i < n; i++) pending.add(data.getProperty("event." + i));
        io.scheduleWithFixedDelay(this::flush, 2, 5, TimeUnit.SECONDS);
    }

    private static ScheduledExecutorService worker(String name) {
        return Executors.newSingleThreadScheduledExecutor(r -> {
            Thread t = new Thread(r, name);
            t.setDaemon(true);
            return t;
        });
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
        List<String> saved = new ArrayList<>(pending);
        if (!next.equals(code)) pending.clear();
        code = next;
        try {
            if (!code.isEmpty()) { append("DIAGNOSTICS_ENABLED"); append("NETWORK " + networkType); }
            persist();
            status = "ожидание подключения";
        } catch (IOException ex) {
            code = old;
            pending.clear();
            pending.addAll(saved);
            throw ex;
        }
    }

    synchronized void event(String event) {
        if (code.isEmpty()) return;
        try { append(event); persist(); }
        catch (IOException ex) { status = "локальная ошибка журнала"; }
    }

    private void append(String event) {
        pending.add("{\"id\":" + ++serial + ",\"wall\":" + System.currentTimeMillis() + ",\"mono\":"
                + TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - started)
                + ",\"session\":\"" + session + "\",\"event\":\"" + event.replace("\\", "\\\\").replace("\"", "\\\"") + "\"}");
        if (pending.size() > 5000) pending.remove(0);
    }

    private void persist() throws IOException {
        Properties data = new Properties();
        data.setProperty("device", device);
        data.setProperty("code", code);
        data.setProperty("serial", Long.toString(serial));
        data.setProperty("size", Integer.toString(pending.size()));
        for (int i = 0; i < pending.size(); i++) data.setProperty("event." + i, pending.get(i));
        Path part = state.resolveSibling(state.getFileName() + ".tmp");
        try (FileOutputStream stream = new FileOutputStream(part.toFile())) { data.store(stream, null); }
        Files.move(part, state, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
    }

    private void flush() {
        List<String> batch;
        String token;
        synchronized (this) {
            if (code.isEmpty() || pending.isEmpty()) return;
            token = code;
            batch = new ArrayList<>(pending.subList(0, Math.min(100, pending.size())));
        }
        HttpsURLConnection http = null;
        try {
            byte[] body = ("{\"device\":\"" + device + "\",\"events\":[" + String.join(",", batch) + "]}")
                    .getBytes(StandardCharsets.UTF_8);
            http = (HttpsURLConnection) endpoint.openConnection();
            http.setSSLSocketFactory(tls);
            http.setInstanceFollowRedirects(false);
            http.setConnectTimeout(4000);
            http.setReadTimeout(4000);
            http.setRequestMethod("POST");
            http.setRequestProperty("Authorization", "Bearer " + token);
            http.setRequestProperty("Content-Type", "application/json");
            http.setDoOutput(true);
            http.setFixedLengthStreamingMode(body.length);
            try (OutputStream out = http.getOutputStream()) { out.write(body); }
            int result = http.getResponseCode();
            if (result == 204) {
                synchronized (this) {
                    pending.removeAll(batch);
                    persist();
                }
                status = "логи отправлены";
            } else status = "сервер ответил " + result + " · повторим";
        } catch (IOException | RuntimeException ex) {
            status = "нет связи с журналом · повторим";
        } finally {
            if (http != null) http.disconnect();
        }
    }
}
