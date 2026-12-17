package mesh.direct;

import java.io.*;
import java.net.InetSocketAddress;
import java.net.Socket;
import java.net.SocketTimeoutException;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.UUID;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.function.Consumer;
import javax.net.ssl.SSLParameters;
import javax.net.ssl.SSLSocket;
import javax.net.ssl.SSLSocketFactory;

/** MQTT 3.1.1, clean session, QoS 0. Payloads are already encrypted by the caller. */
final class Broker implements Closeable {
    private static final String HOST = "broker.hivemq.com";
    private static final int PORT = 8883, LIMIT = 4096, TIMEOUT = 10000;
    private final byte[] subscription;
    private final Consumer<byte[]> inbound;
    private final Consumer<String> log;
    private final ArrayBlockingQueue<byte[]> pending = new ArrayBlockingQueue<>(64);
    private final Thread worker;
    private volatile Socket active;
    private volatile boolean closed, ready;

    Broker(String topic, Consumer<byte[]> inbound, Consumer<String> log) {
        subscription = encodeTopic(topic);
        if (subscription == null) throw new IllegalArgumentException("Invalid topic");
        this.inbound = Objects.requireNonNull(inbound);
        this.log = Objects.requireNonNull(log);
        worker = new Thread(this::run, "mesh-mqtt");
        worker.setDaemon(true);
        worker.start();
    }

    boolean online() { return ready && !closed; }

    boolean offer(String topic, byte[] payload) {
        if (closed || payload == null || payload.length > LIMIT) return false;
        byte[] name = encodeTopic(topic);
        if (name == null) return false;
        byte[] body = new byte[2 + name.length + payload.length];
        body[0] = (byte) (name.length >>> 8);
        body[1] = (byte) name.length;
        System.arraycopy(name, 0, body, 2, name.length);
        System.arraycopy(payload, 0, body, 2 + name.length, payload.length);
        synchronized (pending) {
            return !closed && pending.offer(body);
        }
    }

    private static byte[] encodeTopic(String s) {
        if (s == null || s.isEmpty() || s.length() > 65535 || s.indexOf('\0') >= 0
                || s.indexOf('+') >= 0 || s.indexOf('#') >= 0 || s.startsWith("$share/")
                || !StandardCharsets.UTF_8.newEncoder().canEncode(s)) return null;
        byte[] bytes = s.getBytes(StandardCharsets.UTF_8);
        return bytes.length <= 65535 ? bytes : null;
    }

    @Override public void close() {
        closed = true;
        synchronized (pending) { pending.clear(); }
        worker.interrupt();
        Socket socket = active;
        if (socket != null) {
            try { socket.close(); } catch (IOException ignored) { }
        }
    }

    private void state(String value) {
        try { log.accept(value); } catch (RuntimeException ignored) { }
    }

    private void run() {
        int delay = 1;
        while (!closed) {
            state("connecting");
            try (Socket tcp = new Socket()) {
                active = tcp;
                if (closed) break;
                tcp.connect(new InetSocketAddress(HOST, PORT), TIMEOUT);
                SSLSocketFactory factory = (SSLSocketFactory) SSLSocketFactory.getDefault();
                try (SSLSocket tls = (SSLSocket) factory.createSocket(tcp, HOST, PORT, true)) {
                    tls.setSoTimeout(TIMEOUT);
                    SSLParameters params = tls.getSSLParameters();
                    params.setEndpointIdentificationAlgorithm("HTTPS");
                    tls.setSSLParameters(params);
                    tls.startHandshake();
                    session(tls);
                }
            } catch (IOException | RuntimeException e) {
                if (!closed) state(e.getClass().getSimpleName());
            } finally {
                if (ready) delay = 1;
                ready = false;
                active = null;
            }
            if (closed) break;
            state("offline");
            try { Thread.sleep(delay * 1000L); }
            catch (InterruptedException stopped) { break; }
            delay = Math.min(60, delay * 2);
        }
        state("closed");
    }

    private void session(SSLSocket socket) throws IOException {
        DataInputStream in = new DataInputStream(new BufferedInputStream(socket.getInputStream()));
        OutputStream out = new BufferedOutputStream(socket.getOutputStream());
        ByteArrayOutputStream body = new ByteArrayOutputStream();
        DataOutputStream fields = new DataOutputStream(body);
        fields.writeUTF("MQTT"); // ASCII only
        fields.writeByte(4);
        fields.writeByte(2); // clean session
        fields.writeShort(60);
        fields.writeUTF(UUID.randomUUID().toString().replace("-", "").substring(0, 23));
        send(out, 0x10, body.toByteArray());
        if (in.readInt() != 0x20020000) throw new IOException();

        body.reset();
        fields.writeShort(1);
        fields.writeShort(subscription.length);
        fields.write(subscription);
        fields.writeByte(0);
        send(out, 0x82, body.toByteArray());
        long start = System.nanoTime();
        long ping = start;
        boolean waiting = false;
        while (!closed) {
            long now = System.nanoTime();
            if (!ready && now - start > 10000000000L) throw new SocketTimeoutException();
            if (ready) {
                if (waiting && now - ping > 15000000000L) throw new SocketTimeoutException();
                if (!waiting && now - ping >= 30000000000L) {
                    send(out, 0xc0, new byte[0]);
                    ping = now;
                    waiting = true;
                }
                for (int i = 0; i < 16 && !closed; i++) {
                    byte[] message = pending.peek();
                    if (message == null) break;
                    send(out, 0x30, message);
                    pending.poll();
                }
            }
            // Poll only between packets. A timeout inside a frame ends this session.
            socket.setSoTimeout(150);
            int header;
            try { header = in.readUnsignedByte(); }
            catch (SocketTimeoutException idle) { continue; }
            socket.setSoTimeout(TIMEOUT);
            int size = remaining(in);
            if (header == 0x90 && !ready && size == 3 && in.readUnsignedShort() == 1
                    && in.readUnsignedByte() == 0) {
                ready = true;
                ping = System.nanoTime();
                state("online");
            } else if (header == 0xd0 && waiting && size == 0) {
                waiting = false;
            } else if (header == 0x30 || header == 0x31) {
                // MQTT permits delivery before SUBACK.
                receive(in, size);
            } else {
                throw new IOException();
            }
        }
    }

    private void receive(DataInputStream in, int size) throws IOException {
        if (size < 3 || size > 65537 + LIMIT) throw new IOException();
        int length = in.readUnsignedShort();
        int count = size - 2 - length;
        if (length == 0 || count < 0) throw new IOException();
        if (length != subscription.length || count > LIMIT) {
            discard(in, size - 2);
            return;
        }
        byte[] name = new byte[length];
        in.readFully(name);
        byte[] payload = new byte[count];
        in.readFully(payload);
        if (!closed && Arrays.equals(name, subscription)) {
            try { inbound.accept(payload); }
            catch (RuntimeException e) { state(e.getClass().getSimpleName()); }
        }
    }

    private static void discard(DataInputStream in, int count) throws IOException {
        byte[] buf = new byte[1024];
        while (count > 0) {
            int n = Math.min(count, buf.length);
            in.readFully(buf, 0, n);
            count -= n;
        }
    }

    private static int remaining(DataInputStream in) throws IOException {
        int size = 0;
        for (int shift = 0; shift < 28; shift += 7) {
            int b = in.readUnsignedByte();
            size |= (b & 127) << shift;
            if (b < 128) return size;
        }
        throw new IOException();
    }

    private static void send(OutputStream out, int header, byte[] body) throws IOException {
        out.write(header);
        int n = body.length;
        do {
            int digit = n & 127;
            n >>>= 7;
            out.write(n == 0 ? digit : digit | 128);
        } while (n != 0);
        out.write(body);
        out.flush();
    }
}
