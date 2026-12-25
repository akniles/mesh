package mesh.model;

import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.function.IntFunction;

/**
 * Runs algorithms on scenarios and prints the scorecard. The flooding run
 * decides which messages are reachable, so every algorithm is judged only on
 * what is possible. With --seeds K it runs K independent scenarios and adds
 * the results up.
 */
public final class Model {

    /** Numbers for one algorithm, added up over all scenarios. */
    private static final class Totals {
        int reachable;
        int onTime;
        int eventuallyReachable;
        int eventuallyDelivered;
        int lost;
        int lostAddressChanged;
        final int[] lostByRecipientKind = new int[Kind.values().length];
        long packets;
        double onlineHours;
        final double[] backgroundHours = new double[Kind.values().length];
        final double[] backgroundJoules = new double[Kind.values().length];
        final long[] byType = new long[Payload.Type.values().length];
        final long[] receivedByOpen = new long[Payload.Type.values().length];
        double openHours;
        long bytesSentByOpen, bytesReceivedByOpen;
    }

    private static final Map<String, Totals> totals = new LinkedHashMap<>();

    public static void main(String[] args) {
        Params params = new Params();
        if (args.length % 2 != 0) {
            throw new IllegalArgumentException("options come in pairs: --name value");
        }
        for (int i = 0; i + 1 < args.length; i += 2) {
            params.set(args[i].replaceFirst("^--", ""), args[i + 1]);
        }
        // Tracing prints from inside the runs, so it runs one thing at a time.
        int threads = params.trace.isEmpty() ? params.threads : 1;
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        try {
            // First every scenario and its ceiling, then every algorithm on every scenario.
            List<Future<World>> worlds = new ArrayList<>();
            for (int i = 0; i < params.seeds; i++) {
                Params p = params.withSeed(params.firstSeed + i);
                worlds.add(pool.submit(() -> new World(new Scenario(p))));
            }
            List<World> ready = new ArrayList<>();
            for (Future<World> w : worlds) {
                ready.add(w.get());
            }
            List<String> names = algorithmNames(params);
            List<List<Future<Network>>> runs = new ArrayList<>();
            for (World w : ready) {
                List<Future<Network>> perAlgorithm = new ArrayList<>();
                for (String name : names) {
                    perAlgorithm.add(pool.submit(() -> run(w.scenario, name, factory(w.scenario, name))));
                }
                runs.add(perAlgorithm);
            }
            // Results are added in a fixed order, so the output does not depend on the threads.
            int messages = 0;
            for (int i = 0; i < ready.size(); i++) {
                World w = ready.get(i);
                Scenario scenario = w.scenario;
                if (!params.trace.isEmpty() && !(params.listLosses && params.traceNodes.isEmpty())) {
                    scenario.print(System.out);
                }
                messages += scenario.messages.size();
                if (i == 0 && !params.csv) {
                    printWorld(scenario);
                }
                add(scenario, "ceiling", w.ceiling, null);
                for (int j = 0; j < names.size(); j++) {
                    Network network = runs.get(i).get(j).get();
                    add(scenario, names.get(j), w.ceiling, network);
                    if (names.get(j).equals("flooding")) {
                        compareWithCeiling(scenario, w.ceiling, network);
                    }
                }
            }
            if (params.csv) {
                printCsv(params);
                return;
            }
            System.out.printf("%d scenarios of %d nodes, %d rounds of %.0f s, %d messages in total%n",
                    params.seeds, params.nodes, params.rounds, params.roundSeconds, messages);
            printTable(params);
        } catch (InterruptedException | ExecutionException e) {
            throw new RuntimeException(e);
        } finally {
            pool.shutdown();
        }
    }

    /** A scenario and the time flooding delivers each of its messages. */
    private static final class World {
        final Scenario scenario;
        final int[] ceiling;

        World(Scenario scenario) {
            this.scenario = scenario;
            this.ceiling = new Ceiling(scenario).delivered;
        }
    }

    private static final List<String> ALGORITHMS = List.of(
            "direct-only", "gossip", "mailbox", "friend-trust", "healing", "kademlia", "kademlia-trust", "kademlia-trust+", "kademlia-samples");

    private static List<String> algorithmNames(Params p) {
        List<String> names = new ArrayList<>();
        if (p.checkCeiling) {
            names.add("flooding");
        }
        names.addAll(p.algorithms.isEmpty() ? ALGORITHMS : List.of(p.algorithms.split(",")));
        return names;
    }

    private static IntFunction<Peer> factory(Scenario scenario, String name) {
        int replicas = scenario.params.replicas;
        boolean[] adversary = scenario.adversary;
        return switch (name) {
            case "flooding" -> honest(scenario, Flooding::new);
            case "direct-only" -> honest(scenario, DirectOnly::new);
            case "gossip" -> honest(scenario, Gossip::new);
            case "mailbox" -> v -> new Mailbox(v, new Mailbox.Options(replicas, true, adversary[v], false));
            case "friend-trust" -> v -> new Mailbox(v, new Mailbox.Options(replicas, true, adversary[v], true));
            case "healing" -> v -> new Healing(v, adversary[v]);
            case "kademlia" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.ANYONE, false, false, false));
            case "kademlia-trust" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.TRANSITIVE, false, false, false));
            case "kademlia-trust+" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.TRANSITIVE, true, true, true));
            case "ablation-records" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.TRANSITIVE, true, false, false));
            case "ablation-handoff" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.TRANSITIVE, false, true, false));
            case "ablation-refill" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.TRANSITIVE, false, false, true));
            case "kademlia-samples" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.SAMPLES, true, true, true));
            case "kademlia-local" -> kademlia(scenario, new Kademlia.Options(Kademlia.Trust.LOCAL, true, true, true));
            default -> throw new IllegalArgumentException("unknown algorithm " + name);
        };
    }

    private static IntFunction<Peer> kademlia(Scenario scenario, Kademlia.Options options) {
        int republish = (int) Math.round(scenario.params.republishMinutes * 60 / scenario.params.roundSeconds);
        int replicas = scenario.params.replicas;
        return v -> scenario.adversary[v] ? new KademliaAdversary(v, scenario) : new Kademlia(v, replicas, republish, options);
    }

    private static void compareWithCeiling(Scenario scenario, int[] ceiling, Network flooding) {
        int differ = 0;
        for (Scenario.Message m : scenario.messages) {
            if (isOnTime(scenario, m, ceiling[m.id()]) != isOnTime(scenario, m, flooding.delivered[m.id()])) {
                differ++;
            }
        }
        System.out.printf("seed %d: ceiling and packet flooding disagree on %d of %d messages%n",
                scenario.params.seed, differ, scenario.messages.size());
    }


    /** Adversary nodes do nothing in algorithms where they have nothing to attack. */
    private static IntFunction<Peer> honest(Scenario scenario, IntFunction<Peer> factory) {
        return v -> scenario.adversary[v] ? new Silent(v) : factory.apply(v);
    }

    private static Network run(Scenario scenario, String name, IntFunction<Peer> factory) {
        Params params = scenario.params;
        boolean traced = name.equals(params.trace);
        if (traced) {
            System.out.println("--- packets of " + name + " ---");
        }
        boolean packets = traced && !(params.listLosses && params.traceNodes.isEmpty());
        Network network = new Network(scenario, packets ? System.out : null);
        Peer[] peers = new Peer[params.nodes];
        for (int v = 0; v < params.nodes; v++) {
            peers[v] = factory.apply(v);
        }
        int nextFriendship = 0;
        int nextMessage = 0;
        List<Scenario.Friendship> friendships = scenario.friendships;
        List<Scenario.Message> messages = scenario.messages;

        for (int t = 0; t < params.rounds; t++) {
            // Everyone who becomes a friend this round is added first, then they
            // tell each other what they know, so the introductions are complete.
            int firstNew = nextFriendship;
            while (nextFriendship < friendships.size() && friendships.get(nextFriendship).round() == t) {
                Scenario.Friendship f = friendships.get(nextFriendship++);
                peers[f.a()].friendAdded(f.b(), network.addressOf(f.b(), t));
                peers[f.b()].friendAdded(f.a(), network.addressOf(f.a(), t));
            }
            for (int i = firstNew; i < nextFriendship; i++) {
                Scenario.Friendship f = friendships.get(i);
                peers[f.a()].introduced(f.b(), peers[f.b()].introduction());
                peers[f.b()].introduced(f.a(), peers[f.a()].introduction());
            }
            while (nextMessage < messages.size() && messages.get(nextMessage).round() == t) {
                Scenario.Message m = messages.get(nextMessage++);
                peers[m.from()].messageWritten(m.id(), m.to());
            }
            // Device states hold for the whole round; packets hop once per tick.
            // The OS events (new network, came online) are reported in the first tick.
            for (int tick = t * params.ticksPerRound; tick < (t + 1) * params.ticksPerRound; tick++) {
                boolean firstTick = tick == t * params.ticksPerRound;
                List<List<Packet>> inbox = network.arrivals(tick);
                for (int v = 0; v < params.nodes; v++) {
                    if (!scenario.online[t][v]) {
                        continue;
                    }
                    boolean newSession = firstTick
                            && (t == 0 || scenario.session[t][v] != scenario.session[t - 1][v]);
                    boolean justOnline = firstTick && (t == 0 || !scenario.online[t - 1][v]);
                    Context context = new Context(tick, network.addressOf(v, t),
                            scenario.nat[t][v], scenario.kind[v], scenario.state[t][v], newSession, justOnline);
                    Outbox outbox = new Outbox();
                    peers[v].step(t, context, inbox.get(v), outbox);
                    for (Outbox.Send s : outbox.sends) {
                        network.send(v, tick, s.to(), s.payload(), s.overTcp());
                    }
                }
            }
        }
        network.radio.finish();
        if (traced) {
            for (int v : params.traceNodes) {
                System.out.println("state n" + v + ": " + peers[v].describe());
            }
        }
        if (traced) {
            for (Scenario.Message m : scenario.messages) {
                System.out.printf("message %d delivered at t=%d%n", m.id(), network.delivered[m.id()]);
            }
        }
        return network;
    }

    private static void add(Scenario scenario, String name, int[] ceilingDelivered, Network run) {
        Params p = scenario.params;
        Totals sum = totals.computeIfAbsent(name, k -> new Totals());
        for (Scenario.Message m : scenario.messages) {
            int ceiling = ceilingDelivered[m.id()];
            int arrived = run == null ? ceiling : run.delivered[m.id()];
            if (isOnTime(scenario, m, ceiling)) {
                sum.reachable++;
                if (isOnTime(scenario, m, arrived)) {
                    sum.onTime++;
                } else {
                    sum.lost++;
                    if (p.listLosses && name.equals(p.trace)) {
                        System.out.printf("lost message %d: n%d -> n%d (%s %s) written t=%d deadline t=%d, flooding t=%d%n",
                                m.id(), m.from(), m.to(), scenario.kind[m.to()], scenario.nat[m.round()][m.to()], m.round(), scenario.deadline(m), ceiling);
                    }
                    sum.lostByRecipientKind[scenario.kind[m.to()].ordinal()]++;
                    sum.lostAddressChanged += scenario.addressChangedSinceFriendship(m) ? 1 : 0;
                }
            }
            if (ceiling >= 0) {
                sum.eventuallyReachable++;
                sum.eventuallyDelivered += arrived >= 0 ? 1 : 0;
            }
        }
        if (run == null) {
            return; // the ceiling sends no real packets
        }
        sum.bytesSentByOpen += run.bytesSentByOpen;
        sum.bytesReceivedByOpen += run.bytesReceivedByOpen;
        for (int i = 0; i < sum.byType.length; i++) {
            sum.byType[i] += run.packetsByType[i];
            sum.receivedByOpen[i] += run.receivedByOpen[i];
        }
        long onlineRounds = 0;
        for (int v = 0; v < p.nodes; v++) {
            if (scenario.adversary[v]) {
                continue;
            }
            sum.packets += run.packetsSent[v];
            for (int t = 0; t < p.rounds; t++) {
                onlineRounds += scenario.online[t][v] ? 1 : 0;
                if (scenario.online[t][v] && scenario.nat[t][v] == Nat.OPEN) {
                    sum.openHours += p.roundSeconds / 3600;
                }
                if (scenario.state[t][v] == State.BACKGROUND) {
                    sum.backgroundHours[scenario.kind[v].ordinal()] += p.roundSeconds / 3600;
                }
            }
        }
        sum.onlineHours += onlineRounds * p.roundSeconds / 3600;
        for (Kind kind : Kind.values()) {
            sum.backgroundJoules[kind.ordinal()] += run.radio.backgroundJoules(kind);
        }
    }

    /** Who is online and open by hour, in the first scenario: a check that the world looks as intended. */
    private static void printWorld(Scenario s) {
        Params p = s.params;
        int perHour = (int) Math.round(3600 / p.roundSeconds);
        System.out.println("hour  online  open  open share   (first scenario, honest nodes, measured part)");
        double[] share = s.openShareByHour();
        for (int h = 0; h < 24; h++) {
            int t = p.warmupRounds() + h * perHour;
            if (t >= p.rounds) {
                break;
            }
            int online = 0;
            int open = 0;
            for (int v = 0; v < p.nodes; v++) {
                if (!s.adversary[v] && s.online[t][v]) {
                    online++;
                    open += s.nat[t][v] == Nat.OPEN ? 1 : 0;
                }
            }
            int hour = (int) Math.floor(p.startHour + t * p.roundSeconds / 3600) % 24;
            System.out.printf("%4d %7d %5d %9.1f%%%n", hour, online, open, 100 * share[hour]);
        }
    }

    private static void printCsv(Params p) {
        for (Map.Entry<String, Totals> entry : totals.entrySet()) {
            Totals s = entry.getValue();
            double[] interval = wilson(s.onTime, s.reachable);
            if (s.onlineHours == 0) {
                System.out.printf("%s,%d,%.1f,%.1f,%.1f,%.1f,,,%n", entry.getKey(), s.reachable,
                        percent(s.onTime, s.reachable), interval[0], interval[1],
                        percent(s.eventuallyDelivered, s.eventuallyReachable));
                continue;
            }
            System.out.printf("%s,%d,%.1f,%.1f,%.1f,%.1f,%.0f,%.1f,%.1f,%.2f,%.2f%n",
                    entry.getKey(), s.reachable, percent(s.onTime, s.reachable), interval[0], interval[1],
                    percent(s.eventuallyDelivered, s.eventuallyReachable), s.packets / s.onlineHours,
                    batteryPercentPerDay(s, p, Kind.ANDROID), batteryPercentPerDay(s, p, Kind.IPHONE),
                    kbitPerSecond(s.bytesReceivedByOpen, s.openHours), kbitPerSecond(s.bytesSentByOpen, s.openHours));
        }
    }

    private static void printTable(Params p) {
        System.out.println();
        System.out.printf("%-14s %22s %11s %15s %18s %16s%n", "algorithm", "on time (95% interval)",
                "eventually", "packets/node/h", "Android bg %/day", "iPhone bg %/day");
        for (Map.Entry<String, Totals> entry : totals.entrySet()) {
            Totals s = entry.getValue();
            double[] interval = wilson(s.onTime, s.reachable);
            if (s.onlineHours == 0) {
                System.out.printf("%-14s %6.1f%% (%5.1f..%5.1f) %10.1f%%   reachable: %d on time, %d eventually%n",
                        entry.getKey(), percent(s.onTime, s.reachable), interval[0], interval[1],
                        percent(s.eventuallyDelivered, s.eventuallyReachable), s.reachable, s.eventuallyReachable);
                continue;
            }
            System.out.printf("%-14s %6.1f%% (%5.1f..%5.1f) %10.1f%% %15.0f %18.1f %16.1f%n",
                    entry.getKey(),
                    percent(s.onTime, s.reachable), interval[0], interval[1],
                    percent(s.eventuallyDelivered, s.eventuallyReachable),
                    s.packets / s.onlineHours,
                    batteryPercentPerDay(s, p, Kind.ANDROID),
                    batteryPercentPerDay(s, p, Kind.IPHONE));
            System.out.printf("             an open node receives %.2f kbit/s and sends %.2f kbit/s on average%n",
                    kbitPerSecond(s.bytesReceivedByOpen, s.openHours), kbitPerSecond(s.bytesSentByOpen, s.openHours));
            if (s.lost > 0) {
                System.out.printf("             lost %d of %d: recipient iPhone %d, Android %d, desktop %d; "
                                + "an address changed since they became friends in %d%n",
                        s.lost, s.reachable, s.lostByRecipientKind[0], s.lostByRecipientKind[1],
                        s.lostByRecipientKind[2], s.lostAddressChanged);
            }
            if (p.packetTypes) {
                StringBuilder sent = new StringBuilder();
                StringBuilder received = new StringBuilder();
                for (Payload.Type type : Payload.Type.values()) {
                    long n = s.byType[type.ordinal()];
                    if (n > 0) {
                        sent.append(String.format(" %s %.1f", type, n / s.onlineHours));
                    }
                    long r = s.receivedByOpen[type.ordinal()];
                    if (r > 0) {
                        received.append(String.format(" %s %.1f", type, r / s.openHours));
                    }
                }
                System.out.println("             sent per online node per hour:" + sent);
                System.out.println("             received per open node per hour:" + received);
            }
        }
    }

    /** Radio energy spent while the app is in the background, as a share of the battery per day. */
    private static double batteryPercentPerDay(Totals s, Params p, Kind kind) {
        double hours = s.backgroundHours[kind.ordinal()];
        if (hours == 0) {
            return 0;
        }
        return s.backgroundJoules[kind.ordinal()] / hours * 24 / p.batteryJoules * 100;
    }

    private static double kbitPerSecond(long bytes, double hours) {
        return hours == 0 ? 0 : bytes * 8 / 1000.0 / (hours * 3600);
    }

    /** 95% Wilson score interval for a share, in percent. */
    private static double[] wilson(int successes, int trials) {
        if (trials == 0) {
            return new double[] {0, 0};
        }
        double z = 1.96;
        double share = (double) successes / trials;
        double denominator = 1 + z * z / trials;
        double center = (share + z * z / (2 * trials)) / denominator;
        double half = z * Math.sqrt(share * (1 - share) / trials + z * z / (4.0 * trials * trials)) / denominator;
        return new double[] {100 * (center - half), 100 * (center + half)};
    }

    private static boolean isOnTime(Scenario scenario, Scenario.Message m, int arrivedRound) {
        int deadline = scenario.deadline(m);
        return arrivedRound >= 0 && deadline >= 0 && arrivedRound <= deadline;
    }

    private static double percent(int part, int whole) {
        return whole == 0 ? 0 : 100.0 * part / whole;
    }
}
