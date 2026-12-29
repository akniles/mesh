package mesh.core;

import java.io.BufferedWriter;
import java.io.IOException;
import java.net.InetSocketAddress;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Random;

/**
 * Runs the real Mesh Direct core on a simulated internet (see WanInternet) and
 * measures whether devices stay connected to each other while they go offline
 * and switch networks.
 *
 * Usage: bash sim/runtime/run.sh wan [options]. See sim/runtime/WAN.md.
 */
public final class MeshWan {

    static final class Settings {
        int devices = 200;
        double permanentShare = 0.01;
        double coneShare = 0.5;
        int friendsPerDevice = 8;
        long seed = 42;

        long durationMs = 600_000;
        long drainMs = 60_000;
        long deadlineMs = 60_000;

        long tickMs = 1_000;
        double goOfflinePerTick = 0.002;
        double comeOnlinePerTick = 0.01;
        double switchNetworkPerTick = 0.002;
        double sendPerTick = 0.01;

        long holeLifetimeMs = 60_000;
        double packetLoss = 0.05;
        int latencyMinMs = 20;
        int latencyMaxMs = 150;
        long radioTailMs = 10_000;

        boolean startConnected = true;

        long permanentOutageAtMs = -1;
        double permanentOutageShare = 0.5;

        long sampleEveryMs = 5_000;
        Path samplesCsv;
        Path messagesCsv;
    }

    private final Settings settings;
    private final MeshRuntime.World world;
    private final WanInternet internet;
    private final List<WanInternet.Device> devices = new ArrayList<>();

    private final Random churnRandom;
    private final Random sendRandom;
    private final Random outageRandom;

    private int friendPairs;
    private int pairsConnectedAtStart;

    private final ConnectivityTracker tracker;
    private final List<ConnectivityTracker.Sample> samples = new ArrayList<>();

    MeshWan(Settings settings, MeshRuntime.World world) {
        this.settings = settings;
        this.world = world;
        this.internet = new WanInternet(world, settings.holeLifetimeMs, settings.coneShare,
                settings.radioTailMs, settings.seed ^ 0x510e527fade682d1L);
        this.churnRandom = new Random(settings.seed ^ 0x3c6ef372fe94f82bL);
        this.sendRandom = new Random(settings.seed ^ 0xa54ff53a5f1d36f1L);
        this.outageRandom = new Random(settings.seed ^ 0x6a09e667f3bcc908L);
        this.tracker = new ConnectivityTracker(world, devices);
    }

    // ---------------------------------------------------------------------
    // Building the scenario

    void run() throws Exception {
        createDevices();
        makeFriends();
        for (WanInternet.Device device : devices) {
            internet.connect(device);
        }

        long end = settings.durationMs + settings.drainMs;
        world.pumps(1, end);

        // Same timestamp as the first pump, but scheduled after it,
        // so the apps have already opened their network state.
        if (settings.startConnected) {
            world.at(1, this::connectFriendsAtStart);
        }
        world.at(1, this::takeSample);
        world.at(1 + settings.tickMs, this::tick);
        if (settings.permanentOutageAtMs >= 0) {
            world.at(settings.permanentOutageAtMs, this::permanentOutage);
        }

        world.runTo(end);
        internet.closeAccounting(devices);
    }

    private void createDevices() throws Exception {
        int permanentCount = (int) Math.round(settings.devices * settings.permanentShare);
        List<Integer> order = new ArrayList<>();
        for (int i = 0; i < settings.devices; i++) {
            order.add(i);
        }
        Collections.shuffle(order, new Random(settings.seed ^ 0x9b05688c2b3e6c1fL));

        boolean[] permanent = new boolean[settings.devices];
        for (int i = 0; i < permanentCount; i++) {
            permanent[order.get(i)] = true;
        }

        for (int i = 0; i < settings.devices; i++) {
            int id = world.join();
            devices.add(new WanInternet.Device(id, permanent[id], world.nodes[id]));
        }
    }

    /**
     * Friends are picked uniformly at random from everyone, and both sides add
     * each other's link, as if they had exchanged links in person.
     */
    private void makeFriends() throws Exception {
        Random random = new Random(settings.seed ^ 0x1f83d9abfb41bd6bL);
        int friendsToPick = settings.friendsPerDevice / 2;
        for (int a = 0; a < settings.devices; a++) {
            for (int k = 0; k < friendsToPick; k++) {
                int b = random.nextInt(settings.devices - 1);
                if (b >= a) {
                    b++;
                }
                world.invite(a, b);
                world.invite(b, a);
            }
        }
    }

    /**
     * Starts from a connected network: every pair of friends that could punch
     * through their NATs has just exchanged packets, so both apps know the
     * other's current address and the NAT holes are open.
     * From here on the apps keep or lose these paths on their own.
     */
    private void connectFriendsAtStart() {
        for (WanInternet.Device a : devices) {
            for (WanInternet.Device b : friendsOf(a)) {
                if (b.id <= a.id) {
                    continue;
                }
                friendPairs++;
                if (!a.isOnline() || !b.isOnline() || !WanInternet.canPunchThrough(a, b)) {
                    continue;
                }

                InetSocketAddress[] seen = internet.punch(a, b);
                InetSocketAddress aSeenByB = seen[0];
                InetSocketAddress bSeenByA = seen[1];
                rememberAddress(a, b, bSeenByA);
                rememberAddress(b, a, aSeenByB);
                pairsConnectedAtStart++;
            }
        }
    }

    private void rememberAddress(WanInternet.Device owner, WanInternet.Device friend, InetSocketAddress address) {
        Net.Path path = owner.node.app.net.path(friend.node.app.me().id);
        path.direct = address;
        path.directAt = world.now;
    }

    List<WanInternet.Device> friendsOf(WanInternet.Device device) {
        List<WanInternet.Device> friends = new ArrayList<>();
        for (String friendId : device.node.app.node.ids()) {
            friends.add(devices.get(world.ids.get(friendId)));
        }
        return friends;
    }

    // ---------------------------------------------------------------------
    // What happens every tick

    private void tick() throws Exception {
        if (world.now > settings.durationMs) {
            return;
        }
        for (WanInternet.Device device : devices) {
            changeNetwork(device);
            maybeSendMessage(device);
        }
        world.at(world.now + settings.tickMs, this::tick);
    }

    private void changeNetwork(WanInternet.Device device) {
        double roll = churnRandom.nextDouble();

        if (!device.isOnline()) {
            if (roll < settings.comeOnlinePerTick) {
                internet.connect(device);
            }
            return;
        }

        if (roll < settings.goOfflinePerTick) {
            internet.disconnect(device);
            return;
        }

        boolean canSwitch = !device.permanentAddress;
        if (canSwitch && roll < settings.goOfflinePerTick + settings.switchNetworkPerTick) {
            internet.connect(device);
        }
    }

    /** Offline devices can write messages too; the app queues them. */
    private void maybeSendMessage(WanInternet.Device device) throws Exception {
        if (sendRandom.nextDouble() >= settings.sendPerTick) {
            return;
        }
        List<WanInternet.Device> friends = friendsOf(device);
        if (friends.isEmpty()) {
            return;
        }
        WanInternet.Device friend = friends.get(sendRandom.nextInt(friends.size()));
        world.message(device.id, friend.id);
    }

    /** Takes down a share of the online permanent-address devices at once. */
    private void permanentOutage() {
        for (WanInternet.Device device : devices) {
            if (!device.permanentAddress || !device.isOnline()) {
                continue;
            }
            if (outageRandom.nextDouble() < settings.permanentOutageShare) {
                internet.disconnect(device);
            }
        }
    }

    private void takeSample() {
        samples.add(tracker.sample());
        if (world.now + settings.sampleEveryMs <= settings.durationMs + settings.drainMs) {
            world.at(world.now + settings.sampleEveryMs, this::takeSample);
        }
    }

    // ---------------------------------------------------------------------
    // Report

    void printReport() {
        Settings s = settings;
        ConnectivityTracker.Sample last = samples.get(samples.size() - 1);

        int permanentCount = 0;
        for (WanInternet.Device device : devices) {
            if (device.permanentAddress) {
                permanentCount++;
            }
        }

        print("Scenario");
        print("  devices", s.devices + " (" + permanentCount + " with a permanent address)");
        print("  NAT for phones", percent(s.coneShare) + " cone, " + percent(1 - s.coneShare) + " symmetric");
        print("  friends per device", s.friendsPerDevice);
        print("  duration", seconds(s.durationMs) + " + " + seconds(s.drainMs) + " drain, seed " + s.seed);
        print("  per tick of " + s.tickMs + " ms", "offline " + s.goOfflinePerTick + ", online " + s.comeOnlinePerTick
                + ", switch network " + s.switchNetworkPerTick + ", send " + s.sendPerTick);
        if (s.permanentOutageAtMs >= 0) {
            print("  permanent devices outage", percent(s.permanentOutageShare) + " at " + seconds(s.permanentOutageAtMs));
        }
        print("");

        print("Start");
        print("  friend pairs", friendPairs);
        print("  connected at start", pairsConnectedAtStart + (s.startConnected ? "" : " (start-connected is off)"));
        print("");

        print("Connectivity at the end (online devices only)");
        print("  online", last.online);
        print("  with at least one live friend", last.withLiveFriend);
        print("  largest connected group", last.largestGroup);
        print("  possible if addresses were known", last.possibleWithFriend + " devices, largest group " + last.possibleLargestGroup);
        print("  permanent devices online / connected", last.permanentOnline + " / " + last.permanentWithLiveFriend);
        print("");

        print("Losing and regaining connection");
        print("  lost all live friends", tracker.losses + " times");
        print("  regained a live friend", tracker.recoveries + " times, median after " + millis(MeshRuntime.percentile(tracker.recoveryTimesMs, 50)));
        print("  still cut off at the end", tracker.stillCutOff());
        print("  never connected", tracker.neverConnected());
        print("");

        printMessages();
        print("");
        printTraffic();
        print("");

        print("Packets");
        print("  broadcasts dropped (no broadcast on the internet)", internet.broadcastsDropped);
        print("  lost in transit", internet.lostInTransit);
        print("  sent to an old address", internet.sentToOldAddress);
        print("  sent to an offline device", internet.sentToOfflineDevice);
        print("  blocked by NAT", internet.blockedByNat);
        print("  delivered", internet.delivered);
    }

    private void printMessages() {
        int sent = 0;
        int savedByDeadline = 0;
        int savedByEnd = 0;
        int confirmed = 0;
        List<Long> delays = new ArrayList<>();

        for (MeshRuntime.Message message : world.messages) {
            if (message.sent > settings.durationMs) {
                continue;
            }
            sent++;
            if (message.delivered >= 0) {
                savedByEnd++;
                long delay = message.delivered - message.sent;
                delays.add(delay);
                if (delay <= settings.deadlineMs) {
                    savedByDeadline++;
                }
            }
            if (message.confirmed >= 0) {
                confirmed++;
            }
        }

        print("Messages");
        print("  sent", sent);
        print("  saved by recipient within " + seconds(settings.deadlineMs), savedByDeadline + " (" + share(savedByDeadline, sent) + ")");
        print("  saved by the end", savedByEnd + " (" + share(savedByEnd, sent) + ")");
        print("  confirmed to sender", confirmed + " (" + share(confirmed, sent) + ")");
        print("  delay p50 / p95", millis(MeshRuntime.percentile(delays, 50)) + " / " + millis(MeshRuntime.percentile(delays, 95)));
    }

    /** Traffic and radio per device, counted over the time each device was online. */
    private void printTraffic() {
        List<Double> packetsPerMinute = new ArrayList<>();
        List<Double> radioAwakeShare = new ArrayList<>();
        List<Double> wakeupsPerHour = new ArrayList<>();

        for (WanInternet.Device device : devices) {
            if (device.onlineMs < 60_000) {
                continue;
            }
            double minutes = device.onlineMs / 60_000.0;
            packetsPerMinute.add((device.packetsSent + device.packetsReceived) / minutes);
            radioAwakeShare.add(Math.min(1.0, (double) device.radioAwakeMs / device.onlineMs));
            wakeupsPerHour.add(device.radioWakeups / (minutes / 60));
        }

        print("Traffic per device (devices online at least a minute: " + packetsPerMinute.size() + ")");
        print("  packets per online minute, sent + received", "mean " + decimal(mean(packetsPerMinute)) + ", p95 " + decimal(percentile95(packetsPerMinute)));
        print("  radio awake, share of online time", "mean " + percent(mean(radioAwakeShare)) + " (tail " + seconds(settings.radioTailMs) + ")");
        print("  radio wakeups per online hour", "mean " + decimal(mean(wakeupsPerHour)));
    }

    void writeCsvFiles() throws IOException {
        if (settings.samplesCsv != null) {
            try (BufferedWriter out = Files.newBufferedWriter(settings.samplesCsv)) {
                out.write("time_ms,online,with_live_friend,largest_group,possible_with_friend,possible_largest_group,permanent_online,permanent_with_live_friend\n");
                for (ConnectivityTracker.Sample s : samples) {
                    out.write(s.timeMs + "," + s.online + "," + s.withLiveFriend + "," + s.largestGroup + ","
                            + s.possibleWithFriend + "," + s.possibleLargestGroup + ","
                            + s.permanentOnline + "," + s.permanentWithLiveFriend + "\n");
                }
            }
        }
        if (settings.messagesCsv != null) {
            try (BufferedWriter out = Files.newBufferedWriter(settings.messagesCsv)) {
                out.write("from,to,sequence,sent_ms,delivered_ms,confirmed_ms\n");
                for (MeshRuntime.Message m : world.messages) {
                    out.write(m.from + "," + m.to + "," + m.sequence + "," + m.sent + "," + m.delivered + "," + m.confirmed + "\n");
                }
            }
        }
    }

    // ---------------------------------------------------------------------
    // Formatting helpers

    private static void print(String line) {
        System.out.println(line);
    }

    private static void print(String label, Object value) {
        System.out.printf(Locale.ROOT, "%-52s %s%n", label, value);
    }

    private static String percent(double share) {
        return String.format(Locale.ROOT, "%.1f%%", share * 100);
    }

    private static String share(long part, long whole) {
        return whole == 0 ? "-" : percent((double) part / whole);
    }

    private static String seconds(long ms) {
        return String.format(Locale.ROOT, "%.0f s", ms / 1000.0);
    }

    private static String millis(long ms) {
        return ms < 0 ? "-" : ms + " ms";
    }

    private static String decimal(double value) {
        return Double.isNaN(value) ? "-" : String.format(Locale.ROOT, "%.1f", value);
    }

    private static double mean(List<Double> values) {
        if (values.isEmpty()) {
            return Double.NaN;
        }
        double sum = 0;
        for (double value : values) {
            sum += value;
        }
        return sum / values.size();
    }

    private static double percentile95(List<Double> values) {
        if (values.isEmpty()) {
            return Double.NaN;
        }
        List<Double> sorted = new ArrayList<>(values);
        Collections.sort(sorted);
        int index = (int) Math.ceil(sorted.size() * 0.95) - 1;
        return sorted.get(index);
    }

    // ---------------------------------------------------------------------
    // Command line

    public static void main(String[] args) throws Exception {
        Settings settings = parse(args);
        if (settings == null) {
            return;
        }
        try (MeshRuntime.World world = new MeshRuntime.World(settings.devices, settings.seed,
                settings.packetLoss, settings.latencyMinMs, settings.latencyMaxMs)) {
            MeshWan simulation = new MeshWan(settings, world);
            world.underlay = (node, payload, destination) ->
                    simulation.internet.send(simulation.devices.get(node.id), payload, destination);
            simulation.run();
            simulation.printReport();
            simulation.writeCsvFiles();
        }
    }

    private static Settings parse(String[] args) {
        if (args.length == 1 && args[0].equals("--help")) {
            System.out.println("See sim/runtime/WAN.md for every option.");
            return null;
        }
        if (args.length % 2 != 0) {
            throw new IllegalArgumentException("Options come in pairs: --name value");
        }
        Map<String, String> options = new HashMap<>();
        for (int i = 0; i < args.length; i += 2) {
            options.put(args[i], args[i + 1]);
        }

        Settings s = new Settings();
        s.devices = integer(options, "--devices", s.devices);
        s.permanentShare = probability(options, "--permanent-share", s.permanentShare);
        s.coneShare = probability(options, "--cone-share", s.coneShare);
        s.friendsPerDevice = integer(options, "--friends", s.friendsPerDevice);
        s.seed = number(options, "--seed", s.seed);

        s.durationMs = number(options, "--duration-ms", s.durationMs);
        s.drainMs = number(options, "--drain-ms", s.drainMs);
        s.deadlineMs = number(options, "--deadline-ms", s.deadlineMs);

        s.tickMs = number(options, "--tick-ms", s.tickMs);
        s.goOfflinePerTick = probability(options, "--offline", s.goOfflinePerTick);
        s.comeOnlinePerTick = probability(options, "--online", s.comeOnlinePerTick);
        s.switchNetworkPerTick = probability(options, "--switch", s.switchNetworkPerTick);
        s.sendPerTick = probability(options, "--send", s.sendPerTick);

        s.holeLifetimeMs = number(options, "--hole-lifetime-ms", s.holeLifetimeMs);
        s.packetLoss = probability(options, "--loss", s.packetLoss);
        s.latencyMinMs = integer(options, "--latency-min-ms", s.latencyMinMs);
        s.latencyMaxMs = integer(options, "--latency-max-ms", s.latencyMaxMs);
        s.radioTailMs = number(options, "--radio-tail-ms", s.radioTailMs);

        s.startConnected = bool(options, "--start-connected", s.startConnected);
        s.permanentOutageAtMs = number(options, "--permanent-outage-at-ms", s.permanentOutageAtMs);
        s.permanentOutageShare = probability(options, "--permanent-outage-share", s.permanentOutageShare);

        s.sampleEveryMs = number(options, "--sample-ms", s.sampleEveryMs);
        if (options.containsKey("--samples-csv")) {
            s.samplesCsv = Paths.get(options.remove("--samples-csv"));
        }
        if (options.containsKey("--messages-csv")) {
            s.messagesCsv = Paths.get(options.remove("--messages-csv"));
        }

        if (!options.isEmpty()) {
            throw new IllegalArgumentException("Unknown options: " + options.keySet());
        }
        check(s.devices >= 2, "--devices must be at least 2");
        check(s.friendsPerDevice >= 2 && s.friendsPerDevice < s.devices, "--friends must be between 2 and devices - 1");
        check(s.deadlineMs <= s.drainMs, "--deadline-ms must fit inside --drain-ms");
        check(s.latencyMinMs >= 1 && s.latencyMaxMs >= s.latencyMinMs, "latency range is invalid");
        check(s.goOfflinePerTick + s.switchNetworkPerTick <= 1, "--offline plus --switch must not exceed 1");
        check(s.tickMs >= 1 && s.sampleEveryMs >= 1 && s.durationMs >= 1, "times must be positive");
        return s;
    }

    private static long number(Map<String, String> options, String name, long fallback) {
        String value = options.remove(name);
        return value == null ? fallback : Long.parseLong(value);
    }

    private static int integer(Map<String, String> options, String name, int fallback) {
        String value = options.remove(name);
        return value == null ? fallback : Integer.parseInt(value);
    }

    private static double probability(Map<String, String> options, String name, double fallback) {
        String value = options.remove(name);
        return value == null ? fallback : MeshRuntime.probability(value);
    }

    private static boolean bool(Map<String, String> options, String name, boolean fallback) {
        String value = options.remove(name);
        if (value == null) {
            return fallback;
        }
        check(value.equals("true") || value.equals("false"), name + " must be true or false");
        return Boolean.parseBoolean(value);
    }

    private static void check(boolean condition, String message) {
        if (!condition) {
            throw new IllegalArgumentException(message);
        }
    }
}
