package chat.mesh.gesh;

import android.content.Context;
import android.net.nsd.*;
import android.net.wifi.WifiManager;
import android.os.*;
import java.io.*;
import java.net.*;
import java.util.*;
import java.util.concurrent.*;

final class Network implements NsdManager.DiscoveryListener, NsdManager.RegistrationListener {
    private static final String TYPE = "_meshgesh._tcp.";
    private final NsdManager nsd;
    private final WifiManager.MulticastLock lock;
    private final Logbook book;
    private final String prefix, service;
    private final Runnable received;
    private final Handler ui = new Handler(Looper.getMainLooper());
    private final Map<String, InetSocketAddress> nearby = new ConcurrentHashMap<>();
    private final Queue<NsdServiceInfo> pending = new ArrayDeque<>();
    private final ThreadPoolExecutor io = new ThreadPoolExecutor(5,5,0,TimeUnit.SECONDS,
            new ArrayBlockingQueue<>(12), new ThreadPoolExecutor.AbortPolicy());
    private final ScheduledExecutorService clock = Executors.newSingleThreadScheduledExecutor();
    private volatile ServerSocket server;
    private volatile boolean closed;
    private boolean resolving;

    Network(Context context, Logbook book, String id, Runnable received) {
        nsd = context.getSystemService(NsdManager.class);
        lock = context.getApplicationContext().getSystemService(WifiManager.class).createMulticastLock("mesh");
        this.book = book;
        this.received = received;
        prefix = "Mesh-" + book.room + "-";
        service = prefix + id;
    }

    void start(Runnable failure) {
        lock.acquire();
        io.execute(() -> {
            try {
                server = new ServerSocket(0);
                if (closed) { server.close(); return; }
                ui.post(() -> {
                    if (closed) return;
                    NsdServiceInfo info = new NsdServiceInfo();
                    info.setServiceType(TYPE);
                    info.setServiceName(service);
                    info.setPort(server.getLocalPort());
                    nsd.registerService(info,NsdManager.PROTOCOL_DNS_SD,this);
                    nsd.discoverServices(TYPE,NsdManager.PROTOCOL_DNS_SD,this);
                    clock.scheduleWithFixedDelay(this::sync,2,6,TimeUnit.SECONDS);
                });
                while (!closed) {
                    Socket incoming = server.accept();
                    submit(incoming,null);
                }
            } catch (IOException e) { if (!closed) ui.post(failure); }
        });
    }

    void sync() {
        for (InetSocketAddress address : nearby.values()) submit(new Socket(),address);
    }

    private void submit(Socket socket, InetSocketAddress address) {
        try {
            io.execute(() -> {
                try (Socket s = socket) {
                    if (closed) return;
                    if (address != null) s.connect(address,2200);
                    ScheduledFuture<?> timeout = clock.schedule(() -> closeSocket(s),6,TimeUnit.SECONDS);
                    if (book.exchange(s) && !closed) ui.post(received);
                    timeout.cancel(false);
                } catch (IOException | RejectedExecutionException ignored) { }
            });
        } catch (RejectedExecutionException full) { closeSocket(socket); }
    }

    private static void closeSocket(Socket s) {
        try { s.close(); } catch (IOException ignored) { }
    }

    public void onServiceFound(NsdServiceInfo info) {
        String name = info.getServiceName();
        if (closed || !name.startsWith(prefix) || name.startsWith(service)) return;
        ui.post(() -> {
            if (pending.size() < 32) pending.add(info);
            next();
        });
    }

    private void next() {
        if (closed || resolving || pending.isEmpty()) return;
        resolving = true;
        nsd.resolveService(pending.remove(),new NsdManager.ResolveListener() {
            public void onResolveFailed(NsdServiceInfo i,int code) { done(); }
            public void onServiceResolved(NsdServiceInfo i) {
                if (!closed && i.getHost()!=null && i.getPort()>0 && nearby.size()<24) {
                    InetSocketAddress target = new InetSocketAddress(i.getHost(),i.getPort());
                    nearby.put(i.getServiceName(),target);
                    submit(new Socket(),target);
                }
                done();
            }
            private void done() { ui.post(() -> { resolving=false; next(); }); }
        });
    }

    public void onServiceLost(NsdServiceInfo i) { nearby.remove(i.getServiceName()); }
    public void onServiceRegistered(NsdServiceInfo i) { }
    public void onServiceUnregistered(NsdServiceInfo i) { }
    public void onRegistrationFailed(NsdServiceInfo i,int code) { }
    public void onUnregistrationFailed(NsdServiceInfo i,int code) { }
    public void onDiscoveryStarted(String type) { }
    public void onDiscoveryStopped(String type) { }
    public void onStartDiscoveryFailed(String type,int code) { }
    public void onStopDiscoveryFailed(String type,int code) { }

    void stop() {
        closed=true;
        try { nsd.stopServiceDiscovery(this); } catch (RuntimeException ignored) { }
        try { nsd.unregisterService(this); } catch (RuntimeException ignored) { }
        if (lock.isHeld()) lock.release();
        try { if (server!=null) server.close(); } catch (IOException ignored) { }
        io.shutdown();
        clock.shutdown();
    }
}
