package mesh.core;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Looks at the apps from outside and answers: who can still talk to whom?
 *
 * Two online friends have a live connection when each app has heard from the
 * other within the last few seconds (Net.Path.directFresh). This is the app's
 * own evidence; nothing here is fed back to the apps.
 *
 * For comparison, a "possible" connection is a pair of online friends whose
 * NATs would let them punch through if they knew each other's address.
 */
final class ConnectivityTracker {

    static final class Sample {
        long timeMs;
        int online;
        int withLiveFriend;
        int largestGroup;
        int possibleWithFriend;
        int possibleLargestGroup;
        int permanentOnline;
        int permanentWithLiveFriend;
    }

    private final MeshRuntime.World world;
    private final List<WanInternet.Device> devices;

    // Per device: when it lost its last live friend, or -1 if it has one.
    private final long[] cutOffSince;
    private final boolean[] everConnected;

    long losses;
    long recoveries;
    final List<Long> recoveryTimesMs = new ArrayList<>();

    ConnectivityTracker(MeshRuntime.World world, List<WanInternet.Device> devices) {
        this.world = world;
        this.devices = devices;
        this.cutOffSince = new long[world.nodes.length];
        this.everConnected = new boolean[world.nodes.length];
        Arrays.fill(cutOffSince, -1);
    }

    Sample sample() {
        Groups live = new Groups(devices.size());
        Groups possible = new Groups(devices.size());

        for (WanInternet.Device a : devices) {
            if (!a.isOnline()) {
                continue;
            }
            for (String friendId : a.node.app.node.ids()) {
                WanInternet.Device b = devices.get(world.ids.get(friendId));
                if (b.id <= a.id || !b.isOnline()) {
                    continue;
                }
                if (!knowEachOther(a, b)) {
                    continue;
                }
                if (WanInternet.canPunchThrough(a, b)) {
                    possible.join(a.id, b.id);
                }
                if (haveLiveConnection(a, b)) {
                    live.join(a.id, b.id);
                }
            }
        }

        Sample sample = new Sample();
        sample.timeMs = world.now;
        for (WanInternet.Device device : devices) {
            if (!device.isOnline()) {
                continue;
            }
            sample.online++;
            sample.largestGroup = Math.max(sample.largestGroup, live.sizeOf(device.id));
            sample.possibleLargestGroup = Math.max(sample.possibleLargestGroup, possible.sizeOf(device.id));
            if (live.hasAnyLink(device.id)) {
                sample.withLiveFriend++;
            }
            if (possible.hasAnyLink(device.id)) {
                sample.possibleWithFriend++;
            }
            if (device.permanentAddress) {
                sample.permanentOnline++;
                if (live.hasAnyLink(device.id)) {
                    sample.permanentWithLiveFriend++;
                }
            }
        }

        trackLossesAndRecoveries(live);
        return sample;
    }

    /**
     * A device that is online and has no live friend is cut off. We count how
     * often a connected device becomes cut off and how long it takes to get a
     * live friend back. Going offline ends the episode without counting it.
     */
    private void trackLossesAndRecoveries(Groups live) {
        for (WanInternet.Device device : devices) {
            int id = device.id;
            boolean connected = device.isOnline() && live.hasAnyLink(id);
            boolean cutOff = device.isOnline() && !connected;

            if (connected) {
                if (cutOffSince[id] >= 0) {
                    recoveries++;
                    recoveryTimesMs.add(world.now - cutOffSince[id]);
                    cutOffSince[id] = -1;
                }
                everConnected[id] = true;
            } else if (cutOff) {
                if (everConnected[id] && cutOffSince[id] < 0) {
                    losses++;
                    cutOffSince[id] = world.now;
                }
            } else {
                cutOffSince[id] = -1; // offline
            }
        }
    }

    long stillCutOff() {
        long count = 0;
        for (long since : cutOffSince) {
            if (since >= 0) {
                count++;
            }
        }
        return count;
    }

    long neverConnected() {
        long count = 0;
        for (boolean connected : everConnected) {
            if (!connected) {
                count++;
            }
        }
        return count;
    }

    private static boolean knowEachOther(WanInternet.Device a, WanInternet.Device b) {
        return a.node.app.peers.containsKey(b.node.app.me().id) && b.node.app.peers.containsKey(a.node.app.me().id);
    }

    private boolean haveLiveConnection(WanInternet.Device a, WanInternet.Device b) {
        Net.Path aToB = a.node.app.net.paths.get(b.node.app.me().id);
        Net.Path bToA = b.node.app.net.paths.get(a.node.app.me().id);
        if (aToB == null || bToA == null) {
            return false;
        }
        return aToB.directFresh(world.now) && bToA.directFresh(world.now);
    }

    /** Union-find: which devices are linked, directly or through others. */
    private static final class Groups {
        private final int[] parent;
        private final int[] size;
        private final boolean[] hasLink;

        Groups(int count) {
            parent = new int[count];
            size = new int[count];
            hasLink = new boolean[count];
            for (int i = 0; i < count; i++) {
                parent[i] = i;
                size[i] = 1;
            }
        }

        void join(int a, int b) {
            hasLink[a] = true;
            hasLink[b] = true;
            int rootA = root(a);
            int rootB = root(b);
            if (rootA == rootB) {
                return;
            }
            if (size[rootA] < size[rootB]) {
                int swap = rootA;
                rootA = rootB;
                rootB = swap;
            }
            parent[rootB] = rootA;
            size[rootA] += size[rootB];
        }

        int sizeOf(int device) {
            return size[root(device)];
        }

        boolean hasAnyLink(int device) {
            return hasLink[device];
        }

        private int root(int device) {
            while (parent[device] != device) {
                parent[device] = parent[parent[device]];
                device = parent[device];
            }
            return device;
        }
    }
}
