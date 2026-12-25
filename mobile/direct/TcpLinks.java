package mesh.direct;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.SocketTimeoutException;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

/**
 * TCP connections between Mesh devices, carrying length-prefixed frames.
 *
 * Each link has a reader thread and a writer thread, so a slow or silent peer
 * never blocks the app. Frames that arrive are handed to the Handler from the
 * reader thread; the handler must only queue them.
 *
 * Why TCP: a phone behind NAT can receive pushes only over a connection it
 * opened itself. A UDP mapping closes after 30 to 120 s, so keeping it open
 * would wake the radio every half minute. A TCP mapping lives 15 minutes or
 * more, so one keepalive every 9 minutes is enough.
 */
final class TcpLinks {
    static final int MAX_FRAME = 65535; // the length prefix is two bytes

    interface Handler {
        void frame(byte[] frame, Link link);
    }

    final class Link {
        final InetSocketAddress remote;
        final boolean inbound;
        private final ExecutorService writer;
        private volatile Socket socket;
        private volatile boolean closed;
        volatile long lastUsed;
        private final java.util.concurrent.atomic.AtomicLong queued = new java.util.concurrent.atomic.AtomicLong();

        private Link(InetSocketAddress remote, Socket socket) {
            this.remote = remote;
            this.socket = socket;
            this.inbound = socket != null;
            this.writer = Executors.newSingleThreadExecutor(r -> daemon(r, "mesh-tcp-write"));
            this.lastUsed = clock.now();
        }

        boolean isClosed() {
            return closed;
        }

        /**
         * Queues a frame. An outbound link connects first. If the other side does
         * not read and more than linkQueueBytes pile up, the link is closed, so
         * nobody can make us hold unbounded data.
         */
        void send(byte[] frame) {
            if (closed) {
                return;
            }
            if (queued.addAndGet(frame.length) > settings.linkQueueBytes) {
                close();
                return;
            }
            lastUsed = clock.now();
            writer.execute(() -> {
                queued.addAndGet(-frame.length);
                try {
                    if (socket == null) {
                        connect();
                    }
                    DataOutputStream out = new DataOutputStream(socket.getOutputStream());
                    out.writeShort(frame.length);
                    out.write(frame);
                    out.flush();
                    bytesSent += frame.length + 2;
                } catch (IOException e) {
                    close();
                }
            });
        }

        private void connect() throws IOException {
            Socket s = new Socket();
            s.connect(remote, settings.connectTimeoutMs);
            s.setTcpNoDelay(true);
            s.setKeepAlive(false); // our own keepalive is enough and cheaper
            socket = s;
            startReader(this, s);
        }

        void close() {
            if (closed) {
                return;
            }
            closed = true;
            writer.shutdownNow();
            Socket s = socket;
            if (s != null) {
                try {
                    s.close();
                } catch (IOException ignored) {
                    // already gone
                }
            }
            synchronized (links) {
                links.remove(this);
            }
        }
    }

    interface Clock {
        long now();
    }

    private final Handler handler;
    private final Clock clock;
    private final Settings settings;
    private final List<Link> links = new ArrayList<>();
    private volatile ServerSocket server;
    volatile long bytesSent, bytesReceived;

    TcpLinks(Handler handler, Clock clock, Settings settings) {
        this.handler = handler;
        this.clock = clock;
        this.settings = settings;
    }

    private static Thread daemon(Runnable r, String name) {
        Thread t = new Thread(r, name);
        t.setDaemon(true);
        return t;
    }

    /** Starts accepting connections. Returns the port, or -1 if none could be bound. */
    int listen() {
        if (server != null) {
            return server.getLocalPort();
        }
        ServerSocket s = bind(settings.port);
        if (s == null) {
            s = bind(0);
        }
        if (s == null) {
            return -1;
        }
        server = s;
        ServerSocket accepting = s;
        daemon(() -> acceptLoop(accepting), "mesh-tcp-accept").start();
        return s.getLocalPort();
    }

    private static ServerSocket bind(int port) {
        try {
            ServerSocket s = new ServerSocket();
            s.setReuseAddress(true);
            s.bind(new InetSocketAddress(port), 32);
            return s;
        } catch (IOException e) {
            return null;
        }
    }

    int listenPort() {
        ServerSocket s = server;
        return s == null ? 0 : s.getLocalPort();
    }

    boolean listening() {
        return server != null;
    }

    void stopListening() {
        ServerSocket s = server;
        server = null;
        if (s != null) {
            try {
                s.close();
            } catch (IOException ignored) {
                // closing anyway
            }
        }
        for (Link link : snapshot()) {
            if (link.inbound) {
                link.close();
            }
        }
    }

    private void acceptLoop(ServerSocket s) {
        while (server == s) {
            try {
                Socket socket = s.accept();
                if (inboundCount() >= settings.maxInbound) {
                    socket.close();
                    continue;
                }
                socket.setTcpNoDelay(true);
                Link link = new Link((InetSocketAddress) socket.getRemoteSocketAddress(), socket);
                synchronized (links) {
                    links.add(link);
                }
                startReader(link, socket);
            } catch (IOException e) {
                if (server != s) {
                    return;
                }
            }
        }
    }

    /**
     * A new outbound link. Frames sent on it go out once it has connected.
     * Beyond maxOutbound open links it comes back closed, and frames sent on
     * it are dropped: each link costs two threads.
     */
    Link open(InetSocketAddress to) {
        Link link = new Link(to, null);
        synchronized (links) {
            int outbound = 0;
            for (Link l : links) {
                if (!l.inbound) {
                    outbound++;
                }
            }
            if (outbound >= settings.maxOutbound) {
                link.close();
                return link;
            }
            links.add(link);
        }
        return link;
    }

    private void startReader(Link link, Socket socket) {
        daemon(() -> {
            try {
                socket.setSoTimeout(0);
                DataInputStream in = new DataInputStream(socket.getInputStream());
                while (!link.closed) {
                    int length = in.readUnsignedShort();
                    byte[] frame = new byte[length];
                    in.readFully(frame);
                    bytesReceived += length + 2;
                    link.lastUsed = clock.now();
                    handler.frame(frame, link);
                }
            } catch (SocketTimeoutException e) {
                // fall through and close
            } catch (IOException e) {
                // the other side went away
            }
            link.close();
        }, "mesh-tcp-read").start();
    }

    private int inboundCount() {
        int n = 0;
        for (Link link : snapshot()) {
            if (link.inbound) {
                n++;
            }
        }
        return n;
    }

    List<Link> snapshot() {
        synchronized (links) {
            return new ArrayList<>(links);
        }
    }

    /** Closes links nobody has used for a while, except the ones in keep. */
    void closeIdle(long idleMs, java.util.Set<Link> keep) {
        long now = clock.now();
        for (Link link : snapshot()) {
            if (!keep.contains(link) && now - link.lastUsed > idleMs) {
                link.close();
            }
        }
    }

    void closeAll() {
        stopListening();
        for (Link link : snapshot()) {
            link.close();
        }
    }
}
