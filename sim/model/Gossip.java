package mesh.model;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

/**
 * Baseline: epidemic routing with a bounded cost.
 *
 * Flooding sends to every known address every round. Here a node sends
 * everything it knows to FANOUT random known addresses every INTERVAL_ROUNDS,
 * and right away when it comes online, changes network, or writes a message.
 * Messages and addresses spread from node to node, and a message is delivered
 * when it reaches the recipient. There is no plan about where to send: this is
 * what you get from the classic epidemic schemes in a network where addresses
 * change.
 */
final class Gossip extends Peer {
    static final int INTERVAL_ROUNDS = 6;
    static final int FANOUT = 3;

    private final Random random;
    private final List<Long> addresses = new ArrayList<>();
    private final Set<Long> addressSet = new HashSet<>();
    private final Set<Integer> messages = new HashSet<>();
    private int lastSend = Integer.MIN_VALUE / 2;
    private boolean urgent;

    Gossip(int me) {
        super(me);
        this.random = new Random(me);
    }

    @Override
    void friendAdded(int friend, long address) {
        learn(address);
    }

    @Override
    void messageWritten(int id, int to) {
        messages.add(id);
        urgent = true;
    }

    @Override
    void step(int round, Context context, List<Packet> inbox, Outbox outbox) {
        for (Packet p : inbox) {
            learn(p.from());
            for (long a : p.payload().addresses()) {
                learn(a);
            }
            for (int id : p.payload().messages()) {
                messages.add(id);
            }
        }
        boolean due = urgent || context.newSession() || context.justOnline()
                || round - lastSend >= INTERVAL_ROUNDS;
        if (!due || addresses.isEmpty()) {
            return;
        }
        lastSend = round;
        urgent = false;
        Payload payload = Payload.plain(
                addresses.stream().mapToLong(Long::longValue).toArray(),
                messages.stream().mapToInt(Integer::intValue).toArray());
        for (int i = 0; i < FANOUT; i++) {
            long to = addresses.get(random.nextInt(addresses.size()));
            if (Address.node(to) == me) {
                continue;
            }
            if (context.nat() != Nat.OPEN && Address.isOpen(to)) {
                outbox.sendTcp(to, payload);
            }
            outbox.send(to, payload);
        }
    }

    private void learn(long address) {
        if (Address.node(address) != me && addressSet.add(address)) {
            addresses.add(address);
        }
    }
}
