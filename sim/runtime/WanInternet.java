package mesh.core;

import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.UnknownHostException;
import java.util.HashMap;
import java.util.Map;
import java.util.Random;

/**
 * The internet between devices, with no broadcast, no broker and no STUN.
 *
 * A datagram reaches a device only if it is sent to that device's current
 * public endpoint and the device's NAT lets it in.
 *
 * A phone gets a new public address and a new NAT every time it connects or
 * switches networks. A device with a permanent address keeps the same public
 * IP and port for the whole run and has no NAT. It can still go offline.
 */
final class WanInternet {

    enum Nat {
        /** No NAT. Anyone can send to the device's address. */
        PUBLIC,

        /**
         * One external port for all destinations. A packet gets in only if the
         * device has recently sent something to that exact remote endpoint.
         * This is a "port-restricted cone" NAT.
         */
        CONE,

        /**
         * A different external port for every destination. A packet gets in
         * only from the endpoint the device sent to, and only on the port that
         * was opened for it.
         */
        SYMMETRIC
    }

    /** An open hole in a device's NAT toward one remote endpoint. */
    static final class Hole {
        final int externalPort;
        long closesAt;

        Hole(int externalPort) {
            this.externalPort = externalPort;
        }
    }

    static final class Device {
        final int id;
        final boolean permanentAddress;
        final MeshRuntime.Node node;

        Nat nat;
        InetAddress ip;
        int port;
        final Map<InetSocketAddress, Hole> holes = new HashMap<>();

        long packetsSent;
        long packetsReceived;

        long onlineSince = -1;
        long onlineMs;

        long lastRadioActivity = -1;
        long radioAwakeMs;
        long radioWakeups;

        Device(int id, boolean permanentAddress, MeshRuntime.Node node) {
            this.id = id;
            this.permanentAddress = permanentAddress;
            this.node = node;
        }

        boolean isOnline() {
            return node.online;
        }

        InetSocketAddress publicEndpoint() {
            return new InetSocketAddress(ip, port);
        }
    }

    private final MeshRuntime.World world;
    private final long holeLifetimeMs;
    private final double coneShare;
    private final long radioTailMs;
    private final Random addressRandom;

    private final Map<InetAddress, Device> deviceByIp = new HashMap<>();
    private int nextIp = 0x0B000001; // 11.0.0.1, just a public-looking range

    long broadcastsDropped;
    long lostInTransit;
    long sentToOldAddress;
    long sentToOfflineDevice;
    long blockedByNat;
    long delivered;

    WanInternet(MeshRuntime.World world, long holeLifetimeMs, double coneShare, long radioTailMs, long seed) {
        this.world = world;
        this.holeLifetimeMs = holeLifetimeMs;
        this.coneShare = coneShare;
        this.radioTailMs = radioTailMs;
        this.addressRandom = new Random(seed);
    }

    // ---------------------------------------------------------------------
    // Connecting and disconnecting

    /** The device comes online or moves to another network. */
    void connect(Device device) {
        if (device.permanentAddress) {
            if (device.ip == null) {
                device.ip = newIp();
                device.port = newPort();
                device.nat = Nat.PUBLIC;
                deviceByIp.put(device.ip, device);
            }
        } else {
            forgetAddress(device);
            device.ip = newIp();
            device.port = newPort();
            device.nat = addressRandom.nextDouble() < coneShare ? Nat.CONE : Nat.SYMMETRIC;
            deviceByIp.put(device.ip, device);
        }

        if (!device.isOnline()) {
            device.onlineSince = world.now;
        }
        device.node.online = true;
        device.node.address = device.publicEndpoint();

        // The app sees a network change and starts over on its new address.
        String networkType = device.permanentAddress || addressRandom.nextBoolean() ? "WIFI" : "CELL";
        device.node.app.node.network(networkType, device.node.address);
    }

    void disconnect(Device device) {
        if (device.isOnline()) {
            device.onlineMs += world.now - device.onlineSince;
        }
        device.node.online = false;
        if (!device.permanentAddress) {
            forgetAddress(device);
        }
        device.node.app.node.network("OFFLINE", null);
    }

    /** Adds the time online so far, for devices still online at the end. */
    void closeAccounting(Iterable<Device> devices) {
        for (Device device : devices) {
            if (device.isOnline()) {
                device.onlineMs += world.now - device.onlineSince;
                device.onlineSince = world.now;
            }
        }
    }

    private void forgetAddress(Device device) {
        if (device.ip != null) {
            deviceByIp.remove(device.ip);
        }
        device.ip = null;
        device.holes.clear();
    }

    private InetAddress newIp() {
        int value = nextIp++;
        byte[] bytes = {(byte) (value >>> 24), (byte) (value >>> 16), (byte) (value >>> 8), (byte) value};
        try {
            return InetAddress.getByAddress(bytes);
        } catch (UnknownHostException impossible) {
            throw new AssertionError(impossible);
        }
    }

    private int newPort() {
        return 1024 + addressRandom.nextInt(65536 - 1024);
    }

    // ---------------------------------------------------------------------
    // NAT

    /**
     * Sends through the device's NAT toward a remote endpoint. Opens or
     * refreshes the hole and returns the source endpoint the remote side sees.
     */
    private InetSocketAddress passOutward(Device device, InetSocketAddress remote) {
        if (device.nat == Nat.PUBLIC) {
            return device.publicEndpoint();
        }

        Hole hole = device.holes.get(remote);
        boolean holeIsClosed = hole == null || hole.closesAt < world.now;
        if (holeIsClosed) {
            int externalPort = device.nat == Nat.CONE ? device.port : newPort();
            hole = new Hole(externalPort);
            device.holes.put(remote, hole);
        }
        hole.closesAt = world.now + holeLifetimeMs;
        return new InetSocketAddress(device.ip, hole.externalPort);
    }

    private boolean letsIn(Device device, InetSocketAddress arrivedAt, InetSocketAddress cameFrom) {
        if (device.nat == Nat.PUBLIC) {
            return arrivedAt.getPort() == device.port;
        }
        Hole hole = device.holes.get(cameFrom);
        if (hole == null || hole.closesAt < world.now) {
            return false;
        }
        return hole.externalPort == arrivedAt.getPort();
    }

    /**
     * Whether two devices could open a direct path right now if each already
     * knew the other's current address. With CONE and SYMMETRIC NATs only, at
     * least one side must be PUBLIC or both must be CONE.
     */
    static boolean canPunchThrough(Device a, Device b) {
        if (a.nat == Nat.PUBLIC || b.nat == Nat.PUBLIC) {
            return true;
        }
        return a.nat == Nat.CONE && b.nat == Nat.CONE;
    }

    /**
     * Opens a direct path between two devices as if they had just exchanged
     * packets. Returns the endpoint each side sees for the other: {a as seen
     * by b, b as seen by a}. Only valid when canPunchThrough(a, b).
     */
    InetSocketAddress[] punch(Device a, Device b) {
        InetSocketAddress aSeenByB;
        InetSocketAddress bSeenByA;
        if (a.nat == Nat.SYMMETRIC) {
            bSeenByA = b.publicEndpoint();
            aSeenByB = passOutward(a, bSeenByA);
        } else if (b.nat == Nat.SYMMETRIC) {
            aSeenByB = a.publicEndpoint();
            bSeenByA = passOutward(b, aSeenByB);
        } else {
            aSeenByB = a.publicEndpoint();
            bSeenByA = b.publicEndpoint();
        }
        passOutward(a, bSeenByA);
        passOutward(b, aSeenByB);
        return new InetSocketAddress[] {aSeenByB, bSeenByA};
    }

    // ---------------------------------------------------------------------
    // Packets

    void send(Device from, byte[] payload, InetSocketAddress destination) {
        from.packetsSent++;
        noteRadioActivity(from);

        if (isBroadcast(destination)) {
            broadcastsDropped++;
            return;
        }
        if (!from.isOnline()) {
            return;
        }

        InetSocketAddress source = passOutward(from, destination);

        if (world.packets.nextDouble() < world.currentLoss) {
            lostInTransit++;
            return;
        }
        int latency = world.latencyMin + world.packets.nextInt(world.latencyMax - world.latencyMin + 1);
        world.at(world.now + latency, () -> arrive(from, source, destination, payload));
    }

    private void arrive(Device from, InetSocketAddress source, InetSocketAddress destination, byte[] payload)
            throws Exception {
        Device to = deviceByIp.get(destination.getAddress());
        if (to == null) {
            sentToOldAddress++;
            return;
        }
        if (!to.isOnline()) {
            sentToOfflineDevice++;
            return;
        }
        if (!letsIn(to, destination, source)) {
            blockedByNat++;
            return;
        }

        delivered++;
        to.packetsReceived++;
        noteRadioActivity(to);

        String senderId = to.node.app.net.onDatagram(payload, source, false);
        reportToWorld(from, to, senderId);
    }

    /** Lets the world record message saves and ACKs, the same way the LAN model does. */
    private void reportToWorld(Device from, Device to, String senderId) {
        if (senderId == null) {
            return;
        }
        Integer senderIndex = world.ids.get(senderId);
        if (senderIndex == null) {
            return;
        }
        boolean cameThroughRelay = !senderId.equals(from.node.app.me().id);
        world.observe(world.nodes[senderIndex], to.node, cameThroughRelay);
    }

    private static boolean isBroadcast(InetSocketAddress destination) {
        return "255.255.255.255".equals(destination.getAddress().getHostAddress());
    }

    // ---------------------------------------------------------------------
    // Radio

    /**
     * A cellular radio stays in a high-power state for a while after each
     * packet (the "tail"). Here we add up how long the radio was awake and how
     * many times it had to wake from idle.
     */
    private void noteRadioActivity(Device device) {
        long now = world.now;
        boolean radioWasIdle = device.lastRadioActivity < 0 || now - device.lastRadioActivity > radioTailMs;
        if (radioWasIdle) {
            device.radioWakeups++;
            device.radioAwakeMs += radioTailMs;
        } else {
            device.radioAwakeMs += now - device.lastRadioActivity;
        }
        device.lastRadioActivity = now;
    }
}
