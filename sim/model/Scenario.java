package mesh.model;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;

/**
 * Everything the algorithm does not control, generated once so that every
 * algorithm and the ceiling run on exactly the same world.
 *
 * Each node is a phone or a PC. What it is doing follows the time of day:
 * a PC is on for some hours, a phone is at home on Wi-Fi at night, maybe on
 * Wi-Fi at work during the day, and on LTE otherwise. Whether a node is open
 * depends on the network it is on, not on the device: a home router may give
 * it a public address, LTE almost never does. Home and work networks keep their
 * public address for days, so a node that comes back home is at its old
 * address again. LTE gives a new address every time.
 */
final class Scenario {
    record Friendship(int round, int a, int b) {}

    record Message(int id, int round, int from, int to) {}

    /** Where a node is connected in a round. */
    static final byte NONE = 0, HOME = 1, WORK = 2, LTE = 3;

    /** The kind of PC, by when it is on. Phones have NOT_PC. */
    enum PcProfile { NOT_PC, ALWAYS, EVENING, WORK }

    /** Session numbers with this bit belong to open networks; see Address. */
    static final int OPEN_BIT = 1 << 19;

    final Params params;
    final Kind[] kind;
    final PcProfile[] pc;
    final boolean[] adversary;
    final State[][] state; // [round][node]
    final int[][] session; // [round][node]: the address; OPEN_BIT if the network is open
    final boolean[][] online; // [round][node]: can send and receive
    final byte[][] network; // [round][node]: NONE, HOME, WORK or LTE
    final Nat[][] nat; // [round][node]: the class of the current network
    final List<Friendship> friendships = new ArrayList<>();
    final List<Message> messages = new ArrayList<>();

    private final Random random;

    // Per node: its home, work and LTE networks.
    private final boolean[] homeOpen, workOpen, lteOpen, hasWork;
    private final Nat[] homeNat, workNat, lteNat;
    private final double[] shiftHours;
    private final Set<Long> friendPairs = new HashSet<>();

    Scenario(Params params) {
        this.params = params;
        this.random = new Random(params.seed);
        int n = params.nodes;
        int rounds = params.rounds;
        kind = new Kind[n];
        pc = new PcProfile[n];
        adversary = new boolean[n];
        state = new State[rounds][n];
        session = new int[rounds][n];
        online = new boolean[rounds][n];
        network = new byte[rounds][n];
        nat = new Nat[rounds][n];
        homeOpen = new boolean[n];
        workOpen = new boolean[n];
        lteOpen = new boolean[n];
        hasWork = new boolean[n];
        homeNat = new Nat[n];
        workNat = new Nat[n];
        lteNat = new Nat[n];
        shiftHours = new double[n];

        assignDevicesAndNetworks();
        for (int v = 0; v < n; v++) {
            generateTimeline(v);
        }
        generateFriendships();
        generateMessages();
    }

    // ---- Devices and networks ------------------------------------------------

    private void assignDevicesAndNetworks() {
        Params p = params;
        for (int v = 0; v < p.nodes; v++) {
            double x = random.nextDouble();
            if ((x -= p.androidShare) < 0) {
                kind[v] = Kind.ANDROID;
            } else if ((x -= p.iphoneShare) < 0) {
                kind[v] = Kind.IPHONE;
            } else {
                kind[v] = Kind.DESKTOP;
            }
            pc[v] = PcProfile.NOT_PC;
            if (kind[v] == Kind.DESKTOP) {
                double y = random.nextDouble() * (p.pcAlwaysShare + p.pcEveningShare + p.pcWorkShare);
                pc[v] = y < p.pcAlwaysShare ? PcProfile.ALWAYS
                        : y < p.pcAlwaysShare + p.pcEveningShare ? PcProfile.EVENING : PcProfile.WORK;
            }
            homeOpen[v] = random.nextDouble() < p.homeOpen;
            workOpen[v] = random.nextDouble() < p.workOpen;
            lteOpen[v] = random.nextDouble() < p.lteOpen;
            homeNat[v] = random.nextDouble() < p.homeSymmetric ? Nat.SYMMETRIC : Nat.CONE;
            workNat[v] = random.nextDouble() < p.workSymmetric ? Nat.SYMMETRIC : Nat.CONE;
            lteNat[v] = random.nextDouble() < p.lteSymmetric ? Nat.SYMMETRIC : Nat.CONE;
            hasWork[v] = pc[v] == PcProfile.WORK || (kind[v] != Kind.DESKTOP && random.nextDouble() < p.workWifiShare);
            shiftHours[v] = (random.nextDouble() * 2 - 1) * p.scheduleShiftHours;
        }
        // The adversary runs servers: open, always on, on their own networks.
        List<Integer> nodes = new ArrayList<>();
        for (int v = 0; v < p.nodes; v++) {
            nodes.add(v);
        }
        Collections.shuffle(nodes, random);
        int count = (int) Math.round(p.sybilShare * p.nodes);
        for (int i = 0; i < count; i++) {
            int v = nodes.get(i);
            adversary[v] = true;
            kind[v] = Kind.DESKTOP;
            pc[v] = PcProfile.ALWAYS;
            homeOpen[v] = true;
        }
    }

    // ---- Time of day ---------------------------------------------------------

    /** A piecewise-linear function of the hour of the day, from (hour, value) points. */
    record Profile(double[] hours, double[] values) {
        static Profile of(double... points) {
            double[] h = new double[points.length / 2];
            double[] y = new double[points.length / 2];
            for (int i = 0; i < h.length; i++) {
                h[i] = points[2 * i];
                y[i] = points[2 * i + 1];
            }
            return new Profile(h, y);
        }

        double at(double hour) {
            hour = ((hour % 24) + 24) % 24;
            for (int i = 0; i + 1 < hours.length; i++) {
                if (hour <= hours[i + 1]) {
                    double f = (hour - hours[i]) / (hours[i + 1] - hours[i]);
                    return values[i] + f * (values[i + 1] - values[i]);
                }
            }
            return values[values.length - 1];
        }
    }

    // Shares of nodes in a state at each hour. The points must cover 0 to 24.
    static final Profile PC_EVENING = Profile.of(0, 0.4, 1, 0, 17, 0, 19, 0.8, 23, 0.8, 24, 0.4);
    static final Profile PC_WORK = Profile.of(0, 0, 8, 0, 10, 0.9, 17, 0.9, 19, 0, 24, 0);
    static final Profile PHONE_HOME = Profile.of(0, 0.85, 7, 0.85, 9, 0.2, 17, 0.2, 19, 0.7, 22, 0.7, 23, 0.85, 24, 0.85);
    static final Profile PHONE_WORK = Profile.of(0, 0, 9, 0, 10, 0.6, 17, 0.6, 18, 0, 24, 0);

    double hourOf(int round, int node) {
        return params.startHour + round * params.roundSeconds / 3600 + shiftHours[node];
    }

    /**
     * One step of a two-state chain whose share of "on" follows the profile:
     * an "on" spell lasts meanHours on average, and "off" spells are as long
     * as needed to match the profile.
     */
    private boolean step(boolean on, double share, double meanHours) {
        double leave = params.roundSeconds / (meanHours * 3600);
        if (on) {
            return random.nextDouble() >= leave;
        }
        if (share <= 0) {
            return false;
        }
        double come = share >= 0.99 ? 1 : Math.min(1, leave * share / (1 - share));
        return random.nextDouble() < come;
    }

    // ---- Timelines -----------------------------------------------------------

    private void generateTimeline(int v) {
        Params p = params;
        double dt = p.roundSeconds;
        Map<Long, Integer> sessionOf = new HashMap<>(); // (network, epoch) -> session number
        int nextSession = 1;
        int homeEpoch = 0;
        int workEpoch = 0;
        int lteSession = -1;
        byte previousNetwork = NONE;

        boolean atHome = random.nextDouble() < PHONE_HOME.at(hourOf(0, v));
        boolean atWork = false;
        boolean pcOn = pc[v] == PcProfile.ALWAYS || (pc[v] != PcProfile.NOT_PC && random.nextDouble() < pcShare(v, 0));
        State device = kind[v] == Kind.DESKTOP ? State.FOREGROUND : initialPhoneState();
        int wakeLeft = 0;

        for (int t = 0; t < p.rounds; t++) {
            double hour = hourOf(t, v);
            if (random.nextDouble() < dt / (p.homeAddressDays * 86400)) {
                homeEpoch++;
            }
            if (random.nextDouble() < dt / (p.workAddressDays * 86400)) {
                workEpoch++;
            }

            byte net;
            if (kind[v] == Kind.DESKTOP) {
                if (t > 0 && pc[v] != PcProfile.ALWAYS && !adversary[v]) {
                    pcOn = step(pcOn, pcShare(v, t), p.pcSessionHours);
                }
                device = pcOn ? State.FOREGROUND : State.OFFLINE;
                net = !pcOn ? NONE : pc[v] == PcProfile.WORK ? WORK : HOME;
            } else {
                if (t > 0) {
                    device = nextPhoneState(device, dt);
                    atHome = step(atHome, PHONE_HOME.at(hour), p.wifiSessionHours);
                    atWork = hasWork[v] && !atHome && step(atWork, PHONE_WORK.at(hour), p.wifiSessionHours);
                }
                net = device == State.OFFLINE ? NONE : atHome ? HOME : atWork ? WORK : LTE;
            }

            int address = 0;
            Nat cls = Nat.CONE;
            switch (net) {
                case HOME -> {
                    cls = homeOpen[v] ? Nat.OPEN : homeNat[v];
                    address = sessionOf.computeIfAbsent(((long) HOME << 32) | homeEpoch, k -> 0);
                }
                case WORK -> {
                    cls = workOpen[v] ? Nat.OPEN : workNat[v];
                    address = sessionOf.computeIfAbsent(((long) WORK << 32) | workEpoch, k -> 0);
                }
                case LTE -> {
                    cls = lteOpen[v] ? Nat.OPEN : lteNat[v];
                    boolean newAttach = previousNetwork != LTE;
                    boolean carrierChange = random.nextDouble() < p.switchPerHour * dt / 3600;
                    if (newAttach || carrierChange || lteSession < 0) {
                        lteSession = 0;
                        address = 0;
                    } else {
                        address = session[t - 1][v] & ~OPEN_BIT;
                    }
                }
                default -> address = t > 0 ? session[t - 1][v] & ~OPEN_BIT : 0;
            }
            if (address == 0) {
                address = nextSession++;
                if (net == HOME) {
                    sessionOf.put(((long) HOME << 32) | homeEpoch, address);
                } else if (net == WORK) {
                    sessionOf.put(((long) WORK << 32) | workEpoch, address);
                }
            }
            previousNetwork = net;

            if (device == State.BACKGROUND && kind[v] == Kind.IPHONE) {
                if (wakeLeft == 0 && random.nextDouble() < dt / p.iphoneWakeEverySeconds) {
                    wakeLeft = p.iphoneWakeRounds;
                }
            } else {
                wakeLeft = 0;
            }
            boolean iphoneAwake = wakeLeft > 0;
            if (iphoneAwake) {
                wakeLeft--;
            }

            state[t][v] = device;
            network[t][v] = net;
            nat[t][v] = cls;
            session[t][v] = address | (cls == Nat.OPEN ? OPEN_BIT : 0);
            online[t][v] = net != NONE && switch (device) {
                case FOREGROUND -> true;
                case BACKGROUND -> kind[v] == Kind.ANDROID || iphoneAwake;
                case OFFLINE -> false;
            };
        }
    }

    private double pcShare(int v, int t) {
        return switch (pc[v]) {
            case ALWAYS -> 1;
            case EVENING -> PC_EVENING.at(hourOf(t, v));
            case WORK -> PC_WORK.at(hourOf(t, v));
            case NOT_PC -> 0;
        };
    }

    private State initialPhoneState() {
        double x = random.nextDouble();
        if (x < 0.1) return State.FOREGROUND;
        if (x < 0.95) return State.BACKGROUND;
        return State.OFFLINE;
    }

    private State nextPhoneState(State from, double dt) {
        double x = random.nextDouble();
        for (State to : State.values()) {
            double rate = params.phoneRate(from, to) * dt;
            if (x < rate) {
                return to;
            }
            x -= rate;
        }
        return from;
    }

    boolean wifi(int round, int node) {
        byte net = network[round][node];
        return net == HOME || net == WORK;
    }

    // ---- Friends and messages ------------------------------------------------

    private int randomHonestNode() {
        int v;
        do {
            v = random.nextInt(params.nodes);
        } while (adversary[v]);
        return v;
    }

    private void generateFriendships() {
        int n = params.nodes;
        int initial = (int) (n * params.friendsAverage / 2);
        for (int i = 0; i < initial; i++) {
            addFriendship(0, randomHonestNode(), randomHonestNode());
        }
        List<Integer> bad = new ArrayList<>();
        for (int v = 0; v < n; v++) {
            if (adversary[v]) {
                bad.add(v);
            }
        }
        for (int i = 0; i < params.attackEdges && !bad.isEmpty(); i++) {
            addFriendship(0, bad.get(random.nextInt(bad.size())), randomHonestNode());
        }
        int later = (int) Math.round(params.newFriendshipsPerNodePerDay * n * params.rounds * params.roundSeconds / 86400);
        for (int i = 0; i < later; i++) {
            for (int attempt = 0; attempt < 200; attempt++) {
                int t = random.nextInt(params.rounds);
                int a = randomHonestNode();
                int b = randomHonestNode();
                if (state[t][a] == State.FOREGROUND && state[t][b] == State.FOREGROUND && addFriendship(t, a, b)) {
                    break;
                }
            }
        }
        friendships.sort((x, y) -> Integer.compare(x.round(), y.round()));
    }

    private boolean addFriendship(int round, int a, int b) {
        if (a == b) {
            return false;
        }
        long key = ((long) Math.min(a, b) << 32) | Math.max(a, b);
        if (!friendPairs.add(key)) {
            return false;
        }
        friendships.add(new Friendship(round, a, b));
        return true;
    }

    /** Messages are written only after the warm-up, by a sender who has the app open. */
    private void generateMessages() {
        int first = params.warmupRounds();
        int last = params.rounds - 2 * params.ticksPerRound;
        int count = (int) Math.round(params.messagesPerNodePerDay * params.nodes
                * (last - first) * params.roundSeconds / 86400);
        for (int i = 0; i < count && last > first; i++) {
            for (int attempt = 0; attempt < 200; attempt++) {
                int t = first + random.nextInt(last - first);
                Friendship f = friendships.get(random.nextInt(friendships.size()));
                if (f.round() > t || adversary[f.a()] || adversary[f.b()]) {
                    continue;
                }
                boolean aSends = random.nextBoolean();
                int from = aSends ? f.a() : f.b();
                int to = aSends ? f.b() : f.a();
                if (state[t][from] == State.FOREGROUND && online[t][from]) {
                    messages.add(new Message(messages.size(), t, from, to));
                    break;
                }
            }
        }
        messages.sort((x, y) -> Integer.compare(x.round(), y.round()));
        for (int i = 0; i < messages.size(); i++) {
            Message m = messages.get(i);
            messages.set(i, new Message(i, m.round(), m.from(), m.to()));
        }
    }

    // ---- Deadlines and reports -----------------------------------------------

    /** The deadline T* + 5 s, in ticks. -1 if the recipient never comes online. */
    int deadline(Message m) {
        int wake = firstOnline(m.to(), m.round());
        if (wake < 0) {
            return -1;
        }
        int perRound = params.ticksPerRound;
        int ideal = Math.max(m.round() * perRound + params.hops, wake * perRound + 1) + 1;
        return ideal + params.graceTicks();
    }

    private int firstOnline(int node, int from) {
        for (int t = from; t < params.rounds; t++) {
            if (online[t][node]) {
                return t;
            }
        }
        return -1;
    }

    /** True if the sender's or the recipient's address is not the one they had when they became friends. */
    boolean addressChangedSinceFriendship(Message m) {
        int since = 0;
        for (Friendship f : friendships) {
            if ((f.a() == m.from() && f.b() == m.to()) || (f.a() == m.to() && f.b() == m.from())) {
                since = f.round();
            }
        }
        return session[since][m.from()] != session[m.round()][m.from()]
                || session[since][m.to()] != session[m.round()][m.to()];
    }

    /** Share of online honest nodes that are open, for each hour of the measured part. */
    double[] openShareByHour() {
        int perHour = (int) Math.round(3600 / params.roundSeconds);
        double[] open = new double[24];
        double[] all = new double[24];
        for (int t = params.warmupRounds(); t < params.rounds; t += perHour / 12) {
            int hour = (int) Math.floor(params.startHour + t * params.roundSeconds / 3600) % 24;
            for (int v = 0; v < params.nodes; v++) {
                if (online[t][v] && !adversary[v]) {
                    all[hour]++;
                    if (nat[t][v] == Nat.OPEN) {
                        open[hour]++;
                    }
                }
            }
        }
        for (int h = 0; h < 24; h++) {
            open[h] = all[h] == 0 ? 0 : open[h] / all[h];
        }
        return open;
    }

    /**
     * Prints each node's timeline as runs: "t=0-119 F* HOME open s3" means
     * rounds 0 to 119 in foreground (F), background (B) or offline (.), on the
     * home network, open, at address 3. A star marks rounds in which the node
     * can receive. With --trace-nodes, only those nodes and their friendships
     * and messages are printed.
     */
    void print(java.io.PrintStream out) {
        Set<Integer> only = params.traceNodes;
        String[] netName = {"-", "HOME", "WORK", "LTE"};
        for (int v = 0; v < params.nodes; v++) {
            if (!only.isEmpty() && !only.contains(v)) {
                continue;
            }
            out.printf("n%d %s %s%s%n", v, kind[v], pc[v] == PcProfile.NOT_PC ? "" : pc[v], adversary[v] ? " adversary" : "");
            int start = 0;
            for (int t = 1; t <= params.rounds; t++) {
                boolean same = t < params.rounds && state[t][v] == state[start][v]
                        && session[t][v] == session[start][v] && online[t][v] == online[start][v];
                if (same) {
                    continue;
                }
                char c = switch (state[start][v]) {
                    case FOREGROUND -> 'F';
                    case BACKGROUND -> 'B';
                    case OFFLINE -> '.';
                };
                out.printf("  t=%d-%d %c%s %s %s s%d%n", start, t - 1, c, online[start][v] ? "*" : "",
                        netName[network[start][v]], nat[start][v], session[start][v] & ~OPEN_BIT);
                start = t;
            }
        }
        for (Friendship f : friendships) {
            if (only.isEmpty() || only.contains(f.a()) || only.contains(f.b())) {
                out.printf("friends n%d n%d from t=%d%n", f.a(), f.b(), f.round());
            }
        }
        for (Message m : messages) {
            if (only.isEmpty() || only.contains(m.from()) || only.contains(m.to())) {
                out.printf("message %d: n%d -> n%d written t=%d, deadline t=%d%n",
                        m.id(), m.from(), m.to(), m.round(), deadline(m));
            }
        }
    }
}
