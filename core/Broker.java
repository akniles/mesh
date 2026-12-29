package mesh.core;

import java.io.BufferedInputStream;
import java.io.BufferedOutputStream;
import java.io.ByteArrayOutputStream;
import java.io.Closeable;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.net.InetSocketAddress;
import java.net.Socket;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.BlockingQueue;
import java.util.concurrent.TimeUnit;
import java.util.function.Consumer;
import javax.net.ssl.SSLParameters;
import javax.net.ssl.SSLSocket;
import javax.net.ssl.SSLSocketFactory;

/**
 * A connection to one MQTT 3.1.1 broker over TLS: clean session, QoS 0, no
 * retained messages. It reconnects by itself until closed. What to send and
 * to which topics is up to Rendezvous; here payloads are just bytes.
 */
final class Broker implements Closeable {

    interface Inbound {
        /** Called from the reader thread; must only queue the message. */
        void message(String topic, byte[] payload);
    }

    static final int MAX_PAYLOAD = 6144;
    private static final int CONNECT = 0x10, PUBLISH = 0x30, SUBSCRIBE = 0x82, SUBACK = 0x90, UNSUBSCRIBE = 0xa2,
            UNSUBACK = 0xb0, PING = 0xc0, PONG = 0xd0;
    private static final int TIMEOUT_MS = 10_000;
    private static final long PING_MS = 5 * 60_000; // seldom, to let a phone sleep; NATs keep TCP for 15 minutes or more
    private static final int KEEP_ALIVE_SECONDS = 15 * 60; // the broker drops us after 1.5 times this much silence
    private static final int TOPICS_PER_PACKET = 20;
    private static final long FIRST_PAUSE_MS = 1_000, LONGEST_PAUSE_MS = 10 * 60_000;
    private static final long STABLE_MS = 60_000; // a connection that lived this long resets the pause

    private final String host;
    private final int port;
    private final Inbound inbound;
    private final Consumer<String> log;
    private final Thread reader;
    private final BlockingQueue<byte[]> outgoing = new ArrayBlockingQueue<>(1024); // whole MQTT packets; on connecting we send one per friend
    private final Set<String> topics; // guarded by this
    private boolean connected; // guarded by this; between CONNACK and the end of the session
    private int packetId; // guarded by this
    private int readyAfter; // guarded by this; the last SUBSCRIBE of the initial list
    private volatile boolean ready, closed;
    private volatile Socket active;

    Broker(String host, int port, Set<String> topics, Inbound inbound, Consumer<String> log) {
        this.host = host;
        this.port = port;
        this.topics = new HashSet<>(topics);
        this.inbound = inbound;
        this.log = log;
        reader = new Thread(this::run, "mesh-broker");
        reader.setDaemon(true);
        reader.start();
    }

    /** Connected, and the broker has confirmed our topics. */
    boolean online() {
        return ready && !closed;
    }

    /** Changes what we listen to. */
    synchronized void listen(Set<String> wanted) {
        if (wanted.equals(topics)) {
            return;
        }
        List<String> added = new ArrayList<>(wanted);
        added.removeAll(topics);
        List<String> removed = new ArrayList<>(topics);
        removed.removeAll(wanted);
        topics.clear();
        topics.addAll(wanted);
        if (connected) {
            sendTopics(SUBSCRIBE, added);
            sendTopics(UNSUBSCRIBE, removed);
        }
    }

    /** Sends if we are online; otherwise the message is lost, as with QoS 0 in general. */
    void publish(String topic, byte[] payload) {
        if (online() && payload.length <= MAX_PAYLOAD) {
            outgoing.offer(packet(PUBLISH, out -> {
                out.writeUTF(topic);
                out.write(payload);
            }));
        }
    }

    @Override
    public void close() {
        closed = true;
        reader.interrupt();
        closeQuietly(active);
    }

    // ---- The connection ----------------------------------------------------------------

    private void run() {
        long pause = FIRST_PAUSE_MS;
        while (!closed) {
            long started = System.nanoTime();
            try (Socket tcp = new Socket()) {
                active = tcp;
                tcp.connect(new InetSocketAddress(host, port), TIMEOUT_MS);
                SSLSocketFactory factory = (SSLSocketFactory) SSLSocketFactory.getDefault();
                try (SSLSocket tls = (SSLSocket) factory.createSocket(tcp, host, port, true)) {
                    tls.setSoTimeout(TIMEOUT_MS);
                    SSLParameters params = tls.getSSLParameters();
                    params.setEndpointIdentificationAlgorithm("HTTPS"); // check the host name in the certificate
                    tls.setSSLParameters(params);
                    tls.startHandshake();
                    session(tls);
                }
            } catch (IOException | RuntimeException e) {
                if (!closed) {
                    log.accept(e.getClass().getSimpleName());
                }
            } finally {
                ready = false;
                active = null;
            }
            if ((System.nanoTime() - started) / 1_000_000 > STABLE_MS) {
                pause = FIRST_PAUSE_MS;
            }
            try {
                Thread.sleep(pause);
            } catch (InterruptedException e) {
                return; // closed
            }
            pause = Math.min(LONGEST_PAUSE_MS, pause * 2);
        }
    }

    private void session(SSLSocket socket) throws IOException {
        DataInputStream in = new DataInputStream(new BufferedInputStream(socket.getInputStream()));
        OutputStream out = new BufferedOutputStream(socket.getOutputStream());
        out.write(packet(CONNECT, body -> {
            body.writeUTF("MQTT");
            body.writeByte(4); // MQTT 3.1.1
            body.writeByte(2); // clean session
            body.writeShort(KEEP_ALIVE_SECONDS);
            body.writeUTF(UUID.randomUUID().toString().replace("-", "").substring(0, 23)); // a new client id each time
        }));
        out.flush();
        if (in.readInt() != 0x20020000) {
            throw new IOException("Refused");
        }
        synchronized (this) {
            outgoing.clear();
            sendTopics(SUBSCRIBE, new ArrayList<>(topics));
            readyAfter = packetId;
            connected = true;
        }
        Thread writer = new Thread(() -> write(socket, out), "mesh-broker-write");
        writer.setDaemon(true);
        writer.start();
        try {
            // A live broker answers every PING, so longer silence means the connection is dead.
            socket.setSoTimeout((int) PING_MS + 3 * TIMEOUT_MS);
            while (!closed) {
                read(in);
            }
        } finally {
            synchronized (this) {
                connected = false;
            }
            writer.interrupt();
        }
    }

    private void write(Socket socket, OutputStream out) {
        try {
            long nextPing = System.nanoTime() + PING_MS * 1_000_000;
            while (!closed) {
                byte[] packet = outgoing.poll(nextPing - System.nanoTime(), TimeUnit.NANOSECONDS);
                if (packet == null) {
                    packet = packet(PING, body -> { });
                    nextPing = System.nanoTime() + PING_MS * 1_000_000;
                }
                out.write(packet);
                out.flush();
            }
        } catch (IOException | InterruptedException e) {
            closeQuietly(socket); // the reader sees it and ends the session
        }
    }

    private void read(DataInputStream in) throws IOException {
        int header = in.readUnsignedByte();
        int size = remainingLength(in);
        if (size > MAX_PAYLOAD + 1024) {
            throw new IOException("Too large");
        }
        byte[] body = new byte[size];
        in.readFully(body);
        DataInputStream fields = new DataInputStream(new java.io.ByteArrayInputStream(body));
        if (header == PUBLISH) { // a retained one has another header: nobody of ours sends those
            String topic = fields.readUTF();
            byte[] payload = new byte[fields.available()];
            fields.readFully(payload);
            boolean ours;
            synchronized (this) {
                ours = topics.contains(topic);
            }
            if (ours && !closed) {
                inbound.message(topic, payload);
            }
        } else if (header == SUBACK) {
            boolean first;
            synchronized (this) {
                first = !ready && fields.readUnsignedShort() == readyAfter;
            }
            if (first) {
                ready = true;
                log.accept("online");
            }
        } else if (header != UNSUBACK && header != PONG && header != (PUBLISH | 1)) {
            throw new IOException("Unexpected packet");
        }
    }

    // ---- MQTT packets --------------------------------------------------------------------

    /** Called under this object's lock. */
    private void sendTopics(int type, List<String> list) {
        for (int i = 0; i < list.size(); i += TOPICS_PER_PACKET) {
            List<String> part = list.subList(i, Math.min(list.size(), i + TOPICS_PER_PACKET));
            packetId = packetId % 0xffff + 1; // 1 to 65535
            int id = packetId;
            outgoing.offer(packet(type, out -> {
                out.writeShort(id);
                for (String topic : part) {
                    out.writeUTF(topic);
                    if (type == SUBSCRIBE) {
                        out.writeByte(0); // QoS 0
                    }
                }
            }));
        }
    }

    private static byte[] packet(int header, ProfileFiles.Writer fields) {
        try {
            ByteArrayOutputStream body = new ByteArrayOutputStream();
            fields.save(new DataOutputStream(body));
            ByteArrayOutputStream packet = new ByteArrayOutputStream();
            packet.write(header);
            int left = body.size();
            do { // seven bits per byte, lowest first; the high bit says that more follow
                int digit = left & 127;
                left >>>= 7;
                packet.write(left == 0 ? digit : digit | 128);
            } while (left != 0);
            body.writeTo(packet);
            return packet.toByteArray();
        } catch (IOException e) {
            throw new AssertionError(e); // nothing here does I/O
        }
    }

    private static int remainingLength(DataInputStream in) throws IOException {
        int size = 0;
        for (int shift = 0; shift < 28; shift += 7) {
            int b = in.readUnsignedByte();
            size |= (b & 127) << shift;
            if (b < 128) {
                return size;
            }
        }
        throw new IOException("Bad length");
    }

    private static void closeQuietly(Socket socket) {
        if (socket != null) {
            try {
                socket.close();
            } catch (IOException ignored) {
                // closing anyway
            }
        }
    }
}
