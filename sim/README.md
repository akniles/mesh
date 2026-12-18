# Temporal contacts: first experiment
Run `bash run.sh > results.csv` using GCC/libstdc++ on Linux. No network calls. Three seeds; per seed and condition 20k independent message draws on a shared synthetic population with replacement. All policies see the same draws.

Each phone opens 4/8/16/32 times per day (uniform classes), random minutes within a 16h window offset by group. Sender sends at one sampled opening on day one to another of 20 local friends. Horizon 1440 minutes inclusive. Schedules use minute slots, instantaneous transfers. Each attempted edge independently works for the trial with probability reach_pct, fixed across retries. This is a sensitivity parameter, not measured NAT behavior.

Direct delivery remains enabled. Sender and recipient already know the same candidate addresses. Random policies try 8 or 32; top8of32 picks 8 by known activity class, not future events. First three reachable couriers before direct receipt take copies. Only one intermediate hop. No ACK from couriers, no capacity or contention limits. Arrival is earliest successful path. No discovery, churn of addresses, gossip costs, real OS, radio or security modeled. N changes the sampling population only. No claim of system throughput.

Minute/hour/day are cumulative successful counts over trials. Apart = no endpoint overlap, including unsuccessful messages; rescued = delivered among apart. Deposits = total intermediate copies, no_deposit includes direct successes. Quantiles in minutes among deliveries only (-1 if none).
## Dynamic social contacts and delivery

The separate C++17 event simulator does not change the first experiment or its saved data.

```sh
c++ -std=c++17 -O2 sim/events.cpp -o /tmp/mesh-events
/tmp/mesh-events --self-test
/tmp/mesh-events --nodes 1000 --ticks 100000 --seed 42 --ttl 1000 --trace /tmp/mesh-trace.csv
```

Each tick draws **one** mutually exclusive event. Probabilities are per tick, not per node;
unused probability is idle. Ineligible events are counted as no-ops, not redrawn.

| Option | Default | Event |
| --- | ---: | --- |
| `--p1` | .36 | Sample an online node and a candidate neighbor; add an undirected active link if the other endpoint is online and the edge is absent. |
| `--p2` | .10 | Sample an online node; take it offline and remove all of its active links. |
| `--p3` | .27 | Sample an online sender; attempt a message to a uniformly chosen known contact, including offline contacts. |
| `--p4` | .12 | Bring a uniformly chosen offline node back without restoring any stale links. |
| `--p5` | .10 | Remove a uniformly chosen active link independently of node churn. |

Initially nodes are independently online with probability `--initial-online` (default .70); no
links are active initially. Known contacts are a permanent undirected ring neighborhood with
`--known-degree` neighbors (default 8, reduced on small graphs). On p1, `--random-contact`
(default .15) chooses a candidate from all other nodes instead of the known neighborhood.
A physical link does not import a contact. The ring is a baseline topology, not a population model.

**Delivery:** a direct link delivers immediately. Otherwise the message waits for that exact pair's
next direct contact, including through offline periods, through age `--ttl` ticks inclusive, with
no radio bandwidth or queue limits. The summary distinguishes immediate direct delivery,
delivery by the end, TTL expiry and still-pending messages; latency quantiles use deliveries only.
The hypothetical instantaneous multi-hop count is a separate reachability check at send time.
It does not forward messages, implement store-and-forward via relays, or predict delivery on devices.
The optional trace gives post-event counts and each send's reachability and eventual direct-delivery
tick (-1 means undelivered by the horizon). Both CSVs include headers.

**Connectivity algorithm:** each live edge becomes a half-open interval of ticks. Place each
interval in a segment tree over time and run rollback union-find, with union by size and without
path compression, as you traverse it. At each leaf subtract offline singleton nodes from the
union-find component count. For N nodes, T ticks, L edge lifetimes, and Q sends, the connectivity
pass costs O(T + (L log T + Q) log N) time and O(N + T + L log T) space. Taking a node offline
still visits its incident links. The seeded trace is known before counting, so this is offline
dynamic connectivity; it does not claim logarithmic worst-case online edge updates. For a live
online algorithm, see [Holm, de Lichtenberg and Thorup](https://www.cs.princeton.edu/courses/archive/fall07/cos521/handouts/poly.pdf).
For packet, interference or MAC-level questions, use [ns-3](https://www2.nsnam.org/about/what-is-ns-3/);
this model needs only graph events and deliberately leaves those layers out.

## Run the actual Mesh Direct client core on a virtual LAN

Use this harness for **implemented behavior**; the C++ models above are analytical baselines.

```sh
bash sim/runtime/run.sh --self-test
bash sim/runtime/run.sh --seed 42 --loss .20 --messages-csv /tmp/mesh-messages.csv
```

Each virtual node runs the same Java `Chat`, `Identity` and `Net` logic as the
desktop and Android clients, with its own keys and on-disk profile. The scheduler
runs the existing network tick and hands encrypted datagrams to the existing
receive handler. Only the clock and UDP transport are replaced: discovery,
route cache, encryption, retry timing, durable receive and cumulative ACK all
run in the app. No node is told the topology or sees another node's store. The
harness observes those stores only to score actual delivery and confirmation.
No live traffic, physical radios, Android/Swing UI, STUN, or MQTT is exercised.

Each turn contains several opportunities (default 4 per 500 ms). In **each**
opportunity, independently flip five Bernoulli coins. Schedule selected events
at random offsets within the turn, interleaved with packet arrivals and client
ticks (every 100 ms). A single turn can have several events of the same kind or
different kinds; the probabilities need not sum to one. Equal timestamps use a
stable FIFO tie-break. Ineligible events are counted as no-ops.

| Coin | Default | Action |
| --- | ---: | --- |
| p1 | .65 | Pick a node and a ring neighbor; bring up the link if both are online. |
| p2 | .22 | Pick a node to go offline; remove its active links. |
| p3 | .80 | Pick an online sender by sampling a node without redrawing; send to a random known neighbor, who may be offline. |
| p4 | .28 | Pick a node to come online with a new endpoint; old links are not restored. |
| p5 | .22 | Pick a node and known neighbor; remove their link if active. |

All nodes initially have two known ring neighbors (one for a two-node run);
there are no initial links. Discovery broadcasts are delivered only to active
neighbors. Frames take 20–80 ms, can be independently lost in either direction
(`--loss`), and can drop in flight if the link or endpoint changes. Each run has
a 20-second virtual drain with no new external events by default. World events
and packet loss have separate RNGs: holding seed and event parameters fixed
preserves the external scenario when varying loss. Keys and nonces still use
the app's normal cryptographic RNG.

The summary reports sends, durable deliveries, sender confirmations, losses,
stale addresses and p50/p95 latencies among observed successes. Optional
`--messages-csv` gives the times of each message's two journeys; -1 means
unobserved by the cutoff. The scripted self-test drops the receiver-to-sender
direction, restarts the receiver, checks that the receiver stores one copy,
and confirms the message once the reverse path comes back. It also checks
that a live two-hop path does not deliver through an unimplemented relay.

The JVM scheduler was chosen to run the real Java core with no language bridge.
[ns-3's scheduler](https://www2.nsnam.org/docs/release/3.45/manual/html/events.html)
is a good fit when testing IP, Wi-Fi, contention, or radio models. This harness
tests app behavior on a synthetic virtual LAN and makes no performance claim
about a real network.
