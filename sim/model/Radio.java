package mesh.model;

/**
 * Cellular radio energy. A packet wakes the radio (promotion), which then
 * stays in a high-power state until a tail time has passed with no traffic.
 * Only phones are counted. Energy is split by the device state at the time of
 * the traffic: foreground or background.
 */
final class Radio {
    private final Scenario scenario;
    private final Params params;
    private final int[] lastTouch;
    private final State[] lastState;
    private final boolean[] lastWifi;
    private final double[] foregroundJoules;
    private final double[] backgroundJoules;

    Radio(Scenario scenario) {
        this.scenario = scenario;
        this.params = scenario.params;
        int n = params.nodes;
        lastTouch = new int[n];
        lastState = new State[n];
        lastWifi = new boolean[n];
        foregroundJoules = new double[n];
        backgroundJoules = new double[n];
        java.util.Arrays.fill(lastTouch, -1);
    }

    /** A packet was sent or received in tick t. */
    void touch(int node, int t) {
        if (scenario.kind[node] == Kind.DESKTOP) {
            return;
        }
        int round = t / params.ticksPerRound;
        State now = scenario.state[round][node];
        boolean wifi = scenario.wifi(round, node);
        int previous = lastTouch[node];
        if (previous < 0) {
            add(node, now, promotion(wifi));
        } else {
            double gap = (t - previous) * params.roundSeconds / params.ticksPerRound;
            boolean wasWifi = lastWifi[node];
            if (gap >= tailSeconds(wasWifi) || wasWifi != wifi) {
                add(node, lastState[node], tail(wasWifi));
                add(node, now, promotion(wifi));
            } else {
                add(node, now, gap * tailWatts(wifi));
            }
        }
        lastTouch[node] = t;
        lastState[node] = now;
        lastWifi[node] = wifi;
    }

    /** Adds the tail that follows each phone's last packet. Call once at the end. */
    void finish() {
        for (int v = 0; v < params.nodes; v++) {
            if (lastTouch[v] >= 0) {
                add(v, lastState[v], tail(lastWifi[v]));
            }
        }
    }

    double backgroundJoules(Kind kind) {
        double total = 0;
        for (int v = 0; v < params.nodes; v++) {
            if (scenario.kind[v] == kind) {
                total += backgroundJoules[v];
            }
        }
        return total;
    }

    private double promotion(boolean wifi) {
        return wifi ? params.wifiPromoSeconds * params.wifiPromoWatts : params.promoSeconds * params.promoWatts;
    }

    private double tailSeconds(boolean wifi) {
        return wifi ? params.wifiTailSeconds : params.tailSeconds;
    }

    private double tailWatts(boolean wifi) {
        return wifi ? params.wifiTailWatts : params.tailWatts;
    }

    private double tail(boolean wifi) {
        return tailSeconds(wifi) * tailWatts(wifi);
    }

    private void add(int node, State state, double joules) {
        if (state == State.BACKGROUND) {
            backgroundJoules[node] += joules;
        } else {
            foregroundJoules[node] += joules;
        }
    }
}
