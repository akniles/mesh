package mesh.model;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Flooding, computed directly instead of by sending packets.
 *
 * Flooding means: every online honest node sends everything it knows to every
 * address it knows, every tick, with no cost limit. Then the only question is
 * who knows what. We keep, for every node u:
 *
 *   home[u], work[u], lte[u]  bit w is set if u knows w's current home, work
 *                             or LTE address;
 *   mail[u]                   bit m is set if u holds message m.
 *
 * A packet from u sent in tick t - 1 arrives at v in tick t when u was online
 * then, v is online now, u knows v's current address, and v's network lets it
 * in: an open network always does; a closed one only if v was online in the
 * last tick, so it sent to everything it knows, and knows u's address (a
 * symmetric NAT also needs u to be open). Then v learns everything u knew.
 *
 * Only nodes whose knowledge or state changed can create new deliveries, so
 * each tick looks only at those. This gives the same result as the Flooding
 * peer, much faster.
 */
final class Ceiling {
    private final Scenario s;
    private final Params p;
    private final int n;
    private final int words;
    private final int mailWords;

    private final long[][] home, work, lte, mail;
    private final long[][] toMe; // messages addressed to each node
    final int[] delivered;

    // Per round, as bit masks over nodes.
    private long[] onlineNow, onlinePrev, openNow, openPrev, symmetricNow;
    private long[] atHome, atWork, onLte;
    private byte[] netNow, netPrev;
    private int roundNow = -1;
    private final int[] lastHome, lastWork, lastLte; // the last address seen on each network

    Ceiling(Scenario scenario) {
        s = scenario;
        p = scenario.params;
        n = p.nodes;
        words = (n + 63) / 64;
        int m = scenario.messages.size();
        mailWords = Math.max(1, (m + 63) / 64);
        home = new long[n][words];
        work = new long[n][words];
        lte = new long[n][words];
        mail = new long[n][mailWords];
        toMe = new long[n][mailWords];
        lastHome = new int[n];
        lastWork = new int[n];
        lastLte = new int[n];
        delivered = new int[m];
        Arrays.fill(delivered, -1);
        for (Scenario.Message msg : scenario.messages) {
            set(toMe[msg.to()], msg.id());
        }
        run();
    }

    private void run() {
        int perRound = p.ticksPerRound;
        List<Scenario.Friendship> friendships = s.friendships;
        List<Scenario.Message> messages = s.messages;
        int nextFriendship = 0;
        int nextMessage = 0;
        boolean[] dirty = new boolean[n];
        boolean[] changedThisRound = new boolean[n];

        for (int r = 0; r < p.rounds; r++) {
            startRound(r, changedThisRound);
            for (int v = 0; v < n; v++) {
                if (changedThisRound[v]) {
                    dirty[v] = true;
                }
            }
            while (nextFriendship < friendships.size() && friendships.get(nextFriendship).round() == r) {
                Scenario.Friendship f = friendships.get(nextFriendship++);
                meet(f.a(), f.b());
                dirty[f.a()] = true;
                dirty[f.b()] = true;
            }
            while (nextMessage < messages.size() && messages.get(nextMessage).round() == r) {
                Scenario.Message m = messages.get(nextMessage++);
                set(mail[m.from()], m.id());
                dirty[m.from()] = true;
            }
            for (int tick = r * perRound; tick < (r + 1) * perRound; tick++) {
                if (tick == r * perRound + 1) {
                    // In the second tick, nodes that came online can send for the first time.
                    for (int v = 0; v < n; v++) {
                        if (changedThisRound[v]) {
                            dirty[v] = true;
                        }
                    }
                    onlinePrev = onlineNow;
                    openPrev = openNow;
                    netPrev = netNow;
                }
                dirty = tick(tick, dirty);
            }
        }
    }

    /** Masks for round r, and which nodes changed state since the last round. */
    private void startRound(int r, boolean[] changed) {
        onlinePrev = onlineNow;
        openPrev = openNow;
        netPrev = netNow;
        onlineNow = new long[words];
        openNow = new long[words];
        symmetricNow = new long[words];
        atHome = new long[words];
        atWork = new long[words];
        onLte = new long[words];
        netNow = new byte[n];
        for (int v = 0; v < n; v++) {
            boolean honest = !s.adversary[v];
            if (honest && s.online[r][v]) {
                set(onlineNow, v);
            }
            if (s.nat[r][v] == Nat.OPEN) {
                set(openNow, v);
            } else if (s.nat[r][v] == Nat.SYMMETRIC) {
                set(symmetricNow, v);
            }
            byte net = s.network[r][v];
            netNow[v] = net;
            if (net == Scenario.HOME) {
                set(atHome, v);
            } else if (net == Scenario.WORK) {
                set(atWork, v);
            } else if (net == Scenario.LTE) {
                set(onLte, v);
            }
            changed[v] = false;
            if (r == 0) {
                set(home[v], v);
                set(work[v], v);
                set(lte[v], v);
                changed[v] = true;
                forgetOldAddress(v, net, s.session[r][v]);
                continue;
            }
            if (s.session[r - 1][v] != s.session[r][v] || s.online[r - 1][v] != s.online[r][v]
                    || s.nat[r - 1][v] != s.nat[r][v]) {
                changed[v] = true;
            }
            forgetOldAddress(v, net, s.session[r][v]);
        }
        if (onlinePrev == null) {
            onlinePrev = onlineNow;
            openPrev = openNow;
            netPrev = netNow;
        }
        roundNow = r;
    }

    /**
     * When a node shows up on a network at a different address than the last
     * time it was there, the old address is dead, and nobody knows the new one
     * yet. Its addresses on its other networks stay valid.
     */
    private void forgetOldAddress(int v, byte net, int session) {
        if (net == Scenario.NONE) {
            return;
        }
        int[] last = net == Scenario.HOME ? lastHome : net == Scenario.WORK ? lastWork : lastLte;
        long[][] rows = net == Scenario.HOME ? home : net == Scenario.WORK ? work : lte;
        if (last[v] != session) {
            clearColumn(rows, v);
            last[v] = session;
        }
        set(rows[v], v);
    }

    private void clearColumn(long[][] rows, int v) {
        int w = v >>> 6;
        long bit = ~(1L << (v & 63));
        for (long[] row : rows) {
            row[w] &= bit;
        }
    }

    /** Two new friends hand each other everything they know. */
    private void meet(int a, int b) {
        for (long[][] rows : List.of(home, work, lte, mail)) {
            long[] x = rows[a];
            long[] y = rows[b];
            for (int i = 0; i < x.length; i++) {
                long both = x[i] | y[i];
                x[i] = both;
                y[i] = both;
            }
        }
        checkDelivered(a, -1);
        checkDelivered(b, -1);
    }

    /** Does u know v's address right now? */
    private boolean knowsNow(int u, int v) {
        return switch (netNow[v]) {
            case Scenario.HOME -> get(home[u], v);
            case Scenario.WORK -> get(work[u], v);
            case Scenario.LTE -> get(lte[u], v);
            default -> false;
        };
    }

    /** Did v know the address u sent from in the last tick? */
    private boolean knewSender(int v, int u) {
        return switch (netPrev[u]) {
            case Scenario.HOME -> get(home[v], u);
            case Scenario.WORK -> get(work[v], u);
            case Scenario.LTE -> get(lte[v], u);
            default -> false;
        };
    }

    /** Would a packet sent by u in the last tick get into v now? */
    private boolean delivers(int u, int v) {
        if (u == v || !get(onlinePrev, u) || !get(onlineNow, v) || !knowsNow(u, v)) {
            return false;
        }
        if (get(openNow, v)) {
            return true;
        }
        if (!get(onlinePrev, v) || !knewSender(v, u)) {
            return false;
        }
        return !get(symmetricNow, v) || get(openPrev, u);
    }

    private boolean[] tick(int tick, boolean[] dirty) {
        // Find every delivery this tick that involves a node that changed.
        List<int[]> edges = new ArrayList<>();
        for (int u = 0; u < n; u++) {
            if (!dirty[u]) {
                continue;
            }
            // As a sender: everyone online whose current address u knows.
            if (get(onlinePrev, u)) {
                for (int i = 0; i < words; i++) {
                    long candidates = ((home[u][i] & atHome[i]) | (work[u][i] & atWork[i]) | (lte[u][i] & onLte[i]))
                            & onlineNow[i];
                    while (candidates != 0) {
                        int v = (i << 6) + Long.numberOfTrailingZeros(candidates);
                        candidates &= candidates - 1;
                        if (delivers(u, v)) {
                            edges.add(new int[] {u, v});
                        }
                    }
                }
            }
            // As a receiver: everyone who can get through to it now.
            if (get(onlineNow, u)) {
                for (int i = 0; i < words; i++) {
                    long senders = onlinePrev[i];
                    while (senders != 0) {
                        int x = (i << 6) + Long.numberOfTrailingZeros(senders);
                        senders &= senders - 1;
                        if (!dirty[x] && delivers(x, u)) {
                            edges.add(new int[] {x, u});
                        }
                    }
                }
            }
        }

        // Everyone learns from what the senders knew before this tick.
        boolean[] next = new boolean[n];
        if (edges.isEmpty()) {
            return next;
        }
        long[][][] incoming = new long[n][][];
        for (int[] e : edges) {
            int u = e[0];
            int v = e[1];
            long[][] in = incoming[v];
            if (in == null) {
                in = new long[][] {home[v].clone(), work[v].clone(), lte[v].clone(), mail[v].clone()};
                incoming[v] = in;
            }
            or(in[0], home[u]);
            or(in[1], work[u]);
            or(in[2], lte[u]);
            or(in[3], mail[u]);
        }
        for (int v = 0; v < n; v++) {
            long[][] in = incoming[v];
            if (in == null) {
                continue;
            }
            boolean changed = !Arrays.equals(in[0], home[v]) || !Arrays.equals(in[1], work[v])
                    || !Arrays.equals(in[2], lte[v]) || !Arrays.equals(in[3], mail[v]);
            long[] before = mail[v];
            home[v] = in[0];
            work[v] = in[1];
            lte[v] = in[2];
            mail[v] = in[3];
            if (changed) {
                next[v] = true;
                checkDelivered(v, tick, before);
            }
        }
        return next;
    }

    private void checkDelivered(int v, int tick) {
        checkDelivered(v, tick < 0 ? roundNow * p.ticksPerRound : tick, new long[mailWords]);
    }

    private void checkDelivered(int v, int tick, long[] before) {
        for (int i = 0; i < mailWords; i++) {
            long fresh = mail[v][i] & ~before[i] & toMe[v][i];
            while (fresh != 0) {
                int id = (i << 6) + Long.numberOfTrailingZeros(fresh);
                fresh &= fresh - 1;
                if (delivered[id] < 0) {
                    delivered[id] = tick;
                }
            }
        }
    }

    private static void or(long[] into, long[] from) {
        for (int i = 0; i < into.length; i++) {
            into[i] |= from[i];
        }
    }

    private static boolean get(long[] bits, int i) {
        return (bits[i >>> 6] & (1L << (i & 63))) != 0;
    }

    private static void set(long[] bits, int i) {
        bits[i >>> 6] |= 1L << (i & 63);
    }
}
