package mesh.model;

/** Every number of the model in one place. Times are in seconds. */
final class Params implements Cloneable {
    long seed = 1;
    long firstSeed = 1;
    int seeds = 1; // independent scenarios to run
    boolean listLosses = false;
    boolean csv = false; // print one machine-readable line per algorithm
    double sybilShare = 0; // share of all nodes run by the adversary, all open and always online
    int attackEdges = 0; // friendships between adversary nodes and random honest users
    int replicas = 3; // open nodes that hold a mailbox
    double republishMinutes = 60; // how often a Kademlia mailbox node copies what it holds to the current mailbox nodes
    int threads = Runtime.getRuntime().availableProcessors(); // scenarios and algorithms run in parallel
    String algorithms = ""; // comma-separated names to run; empty runs all
    boolean checkCeiling = false; // also run packet flooding and compare it with the ceiling
    boolean packetTypes = false; // print packets by type
    String trace = ""; // name of the algorithm whose packets are printed
    java.util.Set<Integer> traceNodes = new java.util.HashSet<>(); // if set, trace only these nodes
    int nodes = 200;
    int rounds = 720;
    double roundSeconds = 5; // device states change at most once per round
    int ticksPerRound = 25; // packet hops per round: one hop is 0.2 s

    double udpHoleSeconds = 60;
    double tcpSeconds = 900;
    double loss = 0; // share of packets lost
    double late = 0; // share of packets that take one extra round
    int hops = 10;
    double graceSeconds = 5;

    // Devices. The rest of the nodes are PCs, split by when they are on.
    double androidShare = 0.50;
    double iphoneShare = 0.25;
    double pcAlwaysShare = 0.03, pcEveningShare = 0.14, pcWorkShare = 0.08; // relative weights among PCs
    double workWifiShare = 0.4; // phones that use Wi-Fi at work
    double scheduleShiftHours = 1.5; // each node's day is shifted by up to this much
    double pcSessionHours = 2, wifiSessionHours = 1.5; // mean length of an on-spell
    double startHour = 0;
    double warmupHours = 24; // no messages before this

    // Networks: the chance that a network is open, and that a closed one is symmetric.
    double homeOpen = 0.25, workOpen = 0.05, lteOpen = 0.02;
    double homeSymmetric = 0.2, workSymmetric = 0.5, lteSymmetric = 0.5;
    double homeAddressDays = 10, workAddressDays = 3; // how long a public address lasts

    double switchPerHour = 1;
    double iphoneWakeEverySeconds = 900;
    int iphoneWakeRounds = 6;

    double friendsAverage = 6;
    double newFriendshipsPerNodePerDay = 0.1;
    double messagesPerNodePerDay = 10;

    // Radio (Huang et al., MobiSys 2012). LTE first, then Wi-Fi.
    double promoSeconds = 0.26;
    double promoWatts = 1.2;
    double tailSeconds = 11.6;
    double tailWatts = 1.06;
    double wifiPromoSeconds = 0.08, wifiPromoWatts = 0.12, wifiTailSeconds = 0.24, wifiTailWatts = 0.12;
    double batteryJoules = 55_000;

    /** The same settings with another seed. Fields that are sets are shared and must not change. */
    Params withSeed(long newSeed) {
        try {
            Params copy = (Params) clone();
            copy.seed = newSeed;
            return copy;
        } catch (CloneNotSupportedException e) {
            throw new AssertionError(e);
        }
    }

    int holeRounds() {
        return (int) Math.round(udpHoleSeconds / roundSeconds);
    }

    int tcpRounds() {
        return (int) Math.round(tcpSeconds / roundSeconds);
    }

    int warmupRounds() {
        return (int) Math.round(warmupHours * 3600 / roundSeconds);
    }

    int graceTicks() {
        return (int) Math.ceil(graceSeconds / (roundSeconds / ticksPerRound));
    }

    /** Rate of a phone moving between app states, per second. Offline is about 5% of the time. */
    double phoneRate(State from, State to) {
        if (from == State.FOREGROUND && to == State.BACKGROUND) return 1 / 120.0;
        if (from == State.BACKGROUND && to == State.FOREGROUND) return 1 / 900.0;
        if (from == State.BACKGROUND && to == State.OFFLINE) return 1 / 68400.0;
        if (from == State.OFFLINE && to == State.FOREGROUND) return 1 / 3600.0;
        return 0;
    }

    void set(String key, String value) {
        switch (key) {
            case "seed" -> firstSeed = Long.parseLong(value);
            case "seeds" -> seeds = Integer.parseInt(value);
            case "csv" -> csv = Boolean.parseBoolean(value);
            case "list-losses" -> listLosses = Boolean.parseBoolean(value);
            case "sybil-share" -> sybilShare = Double.parseDouble(value);
            case "attack-edges" -> attackEdges = Integer.parseInt(value);
            case "replicas" -> replicas = Integer.parseInt(value);
            case "republish-minutes" -> republishMinutes = Double.parseDouble(value);
            case "threads" -> threads = Integer.parseInt(value);
            case "algorithms" -> algorithms = value;
            case "check-ceiling" -> checkCeiling = Boolean.parseBoolean(value);
            case "packet-types" -> packetTypes = Boolean.parseBoolean(value);
            case "hours" -> rounds = (int) Math.round(Double.parseDouble(value) * 3600 / roundSeconds);
            case "trace" -> trace = value;
            case "trace-nodes" -> {
                for (String node : value.split(",")) {
                    traceNodes.add(Integer.parseInt(node));
                }
            }
            case "ticks-per-round" -> ticksPerRound = Integer.parseInt(value);
            case "nodes" -> nodes = Integer.parseInt(value);
            case "rounds" -> rounds = Integer.parseInt(value);
            case "messages-per-day" -> messagesPerNodePerDay = Double.parseDouble(value);
            case "warmup-hours" -> warmupHours = Double.parseDouble(value);
            case "home-open" -> homeOpen = Double.parseDouble(value);
            case "work-open" -> workOpen = Double.parseDouble(value);
            case "lte-open" -> lteOpen = Double.parseDouble(value);
            case "udp-hole" -> udpHoleSeconds = Double.parseDouble(value);
            case "loss" -> loss = Double.parseDouble(value);
            case "late" -> late = Double.parseDouble(value);
            case "tcp" -> tcpSeconds = Double.parseDouble(value);
            case "switches-per-hour" -> switchPerHour = Double.parseDouble(value);
            default -> throw new IllegalArgumentException("unknown option --" + key);
        }
    }
}

enum Kind { IPHONE, ANDROID, DESKTOP }

enum Nat { OPEN, CONE, SYMMETRIC }

enum State { OFFLINE, FOREGROUND, BACKGROUND }
