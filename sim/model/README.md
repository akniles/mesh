# Model simulator

This simulator runs the model from [PROBLEM.md](../PROBLEM.md): classes of
NAT, changing addresses, phones that sleep in the background, a daily rhythm,
and the radio's battery cost. It is stage 2 of the [plan](../PLAN.md). It does
not run the real client; [`runtime/MeshWan.java`](../runtime/WAN.md) does that.

Every algorithm runs on the same generated world. A message counts only if
flooding (send everything to every address you know, every tick) would deliver
it on time, so an algorithm is never blamed for the impossible.

## Running it

You need JDK 17 or Docker.

```sh
bash sim/model/run.sh --nodes 300 --hours 48 --seeds 5
```

One scenario of 300 nodes and 48 hours with every algorithm takes about 4
minutes on one core. Scenarios and algorithms run in parallel (`--threads`);
on 4 cores a small test ran 1.8 times faster. Useful options:

| Option | Default | Meaning |
|---|---:|---|
| `--nodes` | 200 | Number of nodes |
| `--hours` | 1 | Simulated time |
| `--warmup-hours` | 24 | No messages before this; nodes get to know each other |
| `--messages-per-day` | 10 | Messages each node writes per day |
| `--seeds`, `--seed` | 1, 1 | How many scenarios, and the first seed |
| `--algorithms` | all | Comma-separated names, see below |
| `--home-open`, `--work-open`, `--lte-open` | 0.25, 0.05, 0.02 | Chance that a network gives a public address |
| `--sybil-share` | 0 | Share of nodes run by the adversary |
| `--replicas` | 3 | Mailbox nodes per user |
| `--udp-hole`, `--tcp` | 60, 900 | NAT lifetimes in seconds |
| `--loss`, `--late` | 0, 0 | Share of packets lost, and delayed by one tick |
| `--switches-per-hour` | 1 | New LTE address without leaving LTE |
| `--threads` | all cores | Scenarios and algorithms run in parallel; the output does not depend on it |
| `--check-ceiling true` | | Also run flooding with real packets and compare (slow) |
| `--csv true` | | One line per algorithm |
| `--trace NAME --trace-nodes 3,7` | | Every packet of that algorithm to or from these nodes, their timelines, and their state at the end |
| `--list-losses true` | | With `--trace`, every message that algorithm lost |

## What it simulates

**Time.** Device states change at most once per 5 s round. A packet takes one
tick, 0.2 s; a round has 25 ticks. The deadline is the ideal time from
PROBLEM.md plus 5 s, counted in ticks.

**Devices.** 50% Android phones, 25% iPhones, 25% PCs. Of the PCs, 3 in 25
are always on, 14 are on in the evening, 8 at work. A phone moves between
foreground, background and offline; an iPhone in the background can receive
only during rare short wakeups. Each node's day is shifted by up to 1.5 hours.

**Daily rhythm.** Piecewise-linear profiles in `Scenario.java` give the share
of nodes in a state at each hour: a phone is at home on Wi-Fi 85% of the
night and 20% of the working day; 40% of phones also have Wi-Fi at work; the
rest of the time a phone is on LTE. A spell on Wi-Fi lasts 1.5 hours on
average, a PC session 2 hours.

**Networks.** Whether a node is open depends on the network, not the device:
a home network is open with probability 25%, a work network 5%, LTE 2%. A
closed network is a cone or a symmetric NAT. Home and work networks keep their
public address for 10 and 3 days on average, so a node that comes back home is
at its old address. LTE gives a new address on every attach and about once an
hour besides. Rules 1–3 of PROBLEM.md decide what gets in: a cone NAT lets in
packets from addresses it sent to within 60 s, a symmetric NAT only from open
nodes, and a TCP connection to an open node lives 15 minutes.

Over a day, 9% to 21% of online nodes are open: many at night, when phones
are at home, few in the working day. The share is not constant.

**Friends.** 900 random pairs at the start, about 6 friends each, and a few
more during the run. When two people become friends, their apps exchange
addresses and whatever the algorithm wants to hand over.

**Messages.** 10 per node per day, written only after the first 24 hours, by a
sender who has the app open.

**Energy.** For phones only: a packet wakes the radio, which then stays in a
high-power state for a while. LTE: 0.26 s at 1.2 W, then 11.6 s at 1.06 W.
Wi-Fi: 0.08 s and 0.24 s at 0.12 W. Only background energy is reported, as a
share of a 55 kJ battery per day.

**Nothing is built into the app.** No list of open nodes. A node learns about
open nodes only from friends and from what those nodes tell it.

**Adversary.** With `--sybil-share q`, a share q of nodes are the adversary's:
open, always online, no friends. They accept messages and drop them. Against
Kademlia they also know the address of every honest open node (by scanning),
send each of them a request every hour to get into their tables, and answer
lookups with their own nodes.

## The ceiling

Flooding with real packets costs O(N³) per tick. `Ceiling.java` computes the
same result directly: for every node, a bit set of whose current address it
knows (home, work and LTE separately) and which messages it holds, updated
tick by tick, looking only at nodes whose knowledge changed. With
`--check-ceiling true` both run; on 2 scenarios of 60 nodes and 3 hours they
agreed on all 96 messages.

## Algorithms

| Name | What it does |
|---|---|
| `ceiling` | Flooding, computed directly. Always 100% by definition; its line shows how many messages are reachable |
| `direct-only` | Sends to each friend at the address from the day they met |
| `gossip` | Sends everything it knows to 3 random known addresses every 30 s |
| `mailbox` | Mailboxes on the 3 open nodes closest to hash(recipient) on a ring; every node tries to know every open node, open nodes share their full lists |
| `friend-trust` | Mailboxes on open nodes reached through friends, chosen once and never changed |
| `healing` | Like `friend-trust`, but a silent mailbox node is replaced and friends are told. See `Healing.java` |
| `kademlia` | Kademlia over open nodes: k-buckets, iterative lookups, mailboxes at the 3 nodes closest to hash(recipient), republished hourly. See `Kademlia.java` |
| `kademlia-trust` | The same, but the table takes only nodes that came through friends; strangers are answered and not added. A reduced form of Whānau |
| `kademlia-samples` | Like `kademlia-trust+`, but nodes that friends name are used only for the lookup at hand, never added to the table |
| `kademlia-local` | Only nodes already in the table (all from friends) take part in lookups; each mailbox node comes through a different friend. Closest to the client in `mobile/direct` |
| `kademlia-trust+` | `kademlia-trust` with the three fixes below |
| `ablation-records`, `ablation-handoff`, `ablation-refill` | `kademlia-trust` with one fix each: friends keep each other's mailbox records (`records`); a node leaving the open network hands its mail on (`handoff`); fewer than R nodes left triggers a new lookup (`refill`) |

`--replicas` sets R (mailbox nodes per user, 3 by default) and `--republish-minutes` how often a mailbox node copies mail to the recipient's other nodes (60 by default).
## Results

300 nodes, 48 hours, messages only in the second day, 5 scenarios, December
2026. Full output in `results/real-300-48h-5seeds.txt` and
`results/real-300-48h-5seeds-sybil10.txt`.

Without an adversary, 14,516 messages that flooding delivers on time:

| | On time (95% interval) | Eventually | Packets per node per hour | Android, background, % battery a day | iPhone, same |
|---|---|---|---|---|---|
| `direct-only` | 18.9% (18.3–19.6) | 33.8% | 4405 | 64.9 | 2.5 |
| `gossip` | 0.3% (0.2–0.4) | 31.3% | 381 | 25.6 | 0.8 |
| `mailbox` | 63.2% (62.4–64.0) | 81.4% | 108 | 4.4 | 0.9 |
| `friend-trust` | 26.8% (26.1–27.5) | 41.0% | 33 | 2.2 | 0.5 |
| `healing` | 86.1% (85.5–86.6) | 90.3% | 626 | 9.7 | 1.3 |
| `kademlia` | 94.8% (94.4–95.1) | 100.0% | 284 | 3.3 | 1.2 |
| `kademlia-trust` | 96.1% (95.7–96.4) | 100.0% | 277 | 2.6 | 1.1 |

With 10% of nodes run by the adversary (other worlds, since adversary nodes
change the draws), 14,479 reachable messages:

| | On time | Eventually |
|---|---|---|
| `kademlia` | 30.6% | 35.1% |
| `kademlia-trust` | 97.2% | 100.0% |
| `mailbox`, `friend-trust`, `healing` | as without an adversary | |

The adversary against `mailbox`, `friend-trust` and `healing` only waits to
be found, and with no friends and no shipped nodes nobody finds it. Those
three lines say nothing about security. Against Kademlia it scans for open
nodes and pushes itself into their tables, and plain Kademlia collapses.

What the numbers say:

- Kademlia delivers almost everything eventually. What it misses on time is
  mostly a node that was offline for hours and finds every open node in its
  table gone or moved; flooding gets through a friend at a stable home
  address, Kademlia has no such path. A PC that slept all night is the typical
  case: PCs are 25% of nodes and 53% to 61% of the losses.
- Taking open nodes only through friends costs nothing without an attack and
  holds at 10% Sybil nodes, as long as the adversary has no friends.
- The target is 99.9% on time and 2% of battery a day. Nothing meets it yet.
  The best is `kademlia-trust`, 96% and 2.6%.

## Kademlia variants, attacks, R and copying

Same setup, 300 nodes, 48 hours. Files in `results/`.

Variants, 5 scenarios, 14,516 reachable messages, R = 3, copying hourly (`kademlia-variants-300-48h.txt`):

| | On time | Packets per node per hour | Android, % a day |
|---|---|---|---|
| `kademlia-trust` | 96.1% | 277 | 2.6 |
| `ablation-refill` | 96.1% | 291 | 2.8 |
| `ablation-handoff` | 96.6% | 323 | 2.6 |
| `kademlia-samples` | 96.8% | 1161 | 5.6 |
| `ablation-records` | 97.3% | 663 | 4.4 |
| `kademlia-trust+` | 97.5% | 1030 | 4.9 |
| `kademlia-local` | 97.8% | 3275 | 7.5 |

Attack: 10% of nodes are the adversary's, and each adversary node has g friendships with honest users (`--attack-edges g`), so it gets into tables through friends (`attack-edges-q10.txt`, `local-q10.txt`):

| g | `kademlia` | `kademlia-trust` | `kademlia-trust+` | `kademlia-samples` | `kademlia-local` |
|---|---|---|---|---|---|
| 0 | 30.6% | 97.3% | 98.3% | 97.7% | 98.4% |
| 3 | 29.5% | 24.8% | 29.1% | 42.6% | 70.3% |
| 10 | 28.0% | 24.2% | 27.4% | 40.7% | 54.4% |
| 30 | 27.2% | 22.5% | 27.2% | 38.1% | 44.8% |

Once the adversary has friends, trusting what friends of friends say breaks down: three friendships per adversary node are enough. Taking only nodes friends name directly, each mailbox through a different friend (`kademlia-local`), holds best and still loses half the messages at g = 30.

R and copying, 3 scenarios, 8722 reachable messages (`replicas.csv`, `replicas-local.csv`, `republish.csv`; newer code, so not comparable with the tables above):

| | On time | Packets per node per hour | Android, % a day | Open node, kbit/s in / out |
|---|---|---|---|---|
| `kademlia-trust`, R = 2, copy every 20 min | 94.5% | 227 | 2.7 | 0.42 / 0.76 |
| `kademlia-trust`, R = 3, 20 min | 97.4% | 297 | 2.9 | 0.63 / 1.08 |
| `kademlia-trust`, R = 5, 20 min | 99.0% | 442 | 3.1 | 1.10 / 1.89 |
| `kademlia-trust`, R = 8, 20 min | 99.7% | 676 | 3.2 | 2.02 / 3.85 |
| `kademlia-trust`, R = 5, 60 min | 98.2% | 370 | 3.0 | 0.71 / 1.36 |
| `kademlia-trust`, R = 5, 10 min | 99.3% | 543 | 3.1 | 1.60 / 2.56 |
| `kademlia-local`, R = 3, 20 min | 99.0% | 2491 | 7.0 | 7.6 / 12.3 |
| `kademlia-local`, R = 5, 20 min | 99.3% | 4146 | 8.2 | 13.1 / 24.2 |
| `kademlia-local`, R = 8, 20 min | 99.3% | 4324 | 8.4 | 13.8 / 25.7 |

`--packet-types true` shows where `kademlia-local` spends its packets: about 1400 per node per hour on lookups (`FIND`, `FOUND`) and 900 on records kept in the DHT (`RECORD_*`). The client has neither: a friend's record comes in the friend's own Chat packets. No variant here is the client exactly; see `mobile/direct/MAILBOXES.md`.

Two fixes found on the way. Kademlia waited 10 s for a dead node during a
lookup, which made almost everything late; the timeout is now 1 s. The
trusted variant dropped nodes after two failures and, taking no strangers,
ended with empty tables in one scenario out of five (0.3% delivered); it now
keeps failed nodes and tries them after the ones that answer.

## Known problems

1. **The friend graph is random.** Real friendships cluster, a few people
   have very many friends, and friends tend to be online at the same times.
   The trusted variants depend on it most.
2. **N is small.** 300 nodes give 30 to 60 open ones. Kademlia's tables are
   nearly complete at this size; at a million nodes lookups take more hops and
   the tables are a tiny sample. Load on open nodes is not measured.
3. **Small samples for the target.** 5 scenarios give about 14,500 reachable
   messages: enough to tell 92% from 95%, not enough to show 99.9%.
4. **Invented parameters.** Device shares, profiles, openness of networks and
   iPhone wakeups are plausible guesses. PLAN stage 4 sweeps them.
5. **The adversary is weak.** It only drops messages. Friendships with
   honest users are modeled (`--attack-edges`); a compromised friend and spam
   are not.
6. **The old algorithms use round-based timeouts.** `mailbox` and `healing`
   wait whole 5 s rounds for answers; `kademlia` waits 1 s. Part of the gap
   may be this, not the design.
7. **Flooding remembers every address it ever saw.** The ceiling is generous:
   a real node would keep fewer.
8. **The energy model is old.** LTE numbers are from 2012; foreground and PC
   energy is not counted.
9. **Same seed, different world.** Adding a random draw anywhere in
   `Scenario` changes every scenario after it. Numbers from different
   versions of the code are not comparable; only algorithms from the same run
   are.

## Code

- `Params.java`: every number, and the command-line options.
- `Scenario.java`: devices, daily profiles, networks and addresses, friends, messages, the adversary, the deadline.
- `Ceiling.java`: which messages flooding delivers, without packets.
- `Network.java`: the delivery rules, loss, and the packet trace.
- `Radio.java`: energy.
- `Peer.java`: what an algorithm may see and do; flooding and direct-only.
- `Gossip.java`, `Mailbox.java`, `Healing.java`, `Kademlia.java`: the other algorithms.
- `Model.java`: runs everything and prints the scorecard.
