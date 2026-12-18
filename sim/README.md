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

## Run the actual Mesh Direct client core on changing network graphs

This harness executes the same Java `Chat`, `Identity` and `Net` as Android
and desktop, with per-node disk profiles and keys. Only clock and UDP transport
are replaced. The simulator controls which links can carry packets; it never
fills Mesh's route cache. Each Mesh process builds its own view with its
actual discovery packets, endpoint observations, retry timers, and ACKs.

```sh
bash sim/runtime/run.sh --self-test
bash sim/runtime/run.sh --nodes 24 --seed 42 --topology clustered --mean-degree 4 \
  --latency-min-ms 100 --latency-max-ms 300 --loss .2 \
  --p1 .85 --p2 .15 --p3 .80 --p4 .40 --p5 .15 --p6 .12 \
  --messages-csv /tmp/mesh-messages.csv --views-csv /tmp/mesh-views.csv
```

- **Candidate network:** choose `random` (default), `clustered`, `hubs`, `ring`,
  or `complete`. Random, clustered and hubs choose the same edge count for the
  same node count and mean degree, weighting intra-cluster edges or hub endpoints
  for the latter two. Alternatively, `--graph-file graph.csv --nodes N` reads a
  supplied undirected edge list of zero-based `u,v` pairs, no header; blank and
  `#` lines are accepted. Isolated nodes are allowed. The candidate graph is
  hidden from the app. No links start active.
- **Contacts and discoveries:** each node starts with up to `--initial-contacts`
  manually imported contact links (default 2; 0 starts with empty address books).
  Import uses Mesh's actual `Chat.add`; it does not install a route. P6 performs
  another one-sided import; `--remote-invite` (default .15) picks from the whole
  population rather than just potential neighbors. An authenticated inbound
  datagram can create a reciprocal contact through production code. P3 uses
  the sender app's resulting address book, not the candidate graph. A packet
  link alone cannot introduce two strangers.
- **Timing:** default 100 turns of 500 ms, four opportunities per turn.
  Each opportunity independently flips all six coins; multiple events can
  land in the same turn. Callbacks are scheduled at random offsets and
  interleaved with packet arrivals and client ticks every 100 ms. Same-time
  events run FIFO. The sender's activity, contact imports and network events
  are seeded independently of packet loss, though app-learned contacts can
  change which sends are admitted or which target is selected.

| Coin | Default | Action |
| --- | ---: | --- |
| p1 | .65 | Pick a node and candidate neighbor; add the live link if both are online. |
| p2 | .22 | Take a sampled online node offline and remove all of its live links. |
| p3 | .80 | Ask a sampled node to send to a contact its app knows. Offline senders can queue too. |
| p4 | .28 | Bring a sampled offline node online at a fresh UDP endpoint, without restoring links. |
| p5 | .22 | Remove a sampled node–candidate edge if active. |
| p6 | .12 | Give a sampled online node another person's invite link. |

Impossible events count as no-ops. The probabilities **need not sum to one**.
Frames take a configurable uniform integer delay (default 20–80 ms).
The same latency and loss settings apply in both directions. Packets can also
be lost in flight if a link drops or an endpoint changes. These are synthetic
LAN scenarios, not measurements of Wi-Fi, NAT, MQTT, STUN, or human mobility.

The summary counts durable deliveries and sender confirmations by a fixed
deadline from each send (default 20 s), and by the end. `--drain-ms` must be at
least `--deadline-ms` so every send gets equal follow-up. Message CSV rows include
actual sender sequence number and send, save and ACK times (-1 if not observed).
The optional views CSV compares possible links and live links with each
app's actual contacts and fresh endpoint cache at the cutoff. It is scoring
output only; the virtual nodes never consult it.

The self-test checks ACK outage across a restart, two-hop non-delivery versus
direct reconnect, and one-sided import followed by real discovery with 320 ms
one-way packet latency. `sim/runtime/results.csv` preserves the old fixed-ring
baseline; `sim/runtime/graph-results.csv` is the configurable-graph sweep.

Sweep settings: seed 42, 24 nodes, candidate mean degree 4, 8 opportunities per
turn and 20% random frame loss, with other options at defaults. For each of
random, clustered and hubs, compare 20–80 ms to 300–600 ms per packet, then
restore 20–80 ms and set `--p1 .9 --p2 .44 --p4 .55 --p5 .40`. This last row is
a compound churn stress test. To read results, use each row's own accepted-send
denominator; the actual address books and admitted workload can differ.

## Grow the network to 1,000 Mesh nodes

```sh
bash sim/runtime/run.sh growth --self-test
bash sim/runtime/run.sh growth --target 1000 --arrival-rate 60 --toggle .04 \\
  --messages-csv /tmp/mesh-growth-messages.csv
```

Starts empty. The next join is scheduled with an exponential interarrival
time (rounded to milliseconds, minimum 1 ms); `--arrival-rate` is the input
rate in joins per virtual second. A new node starts online and opens a new
Mesh app profile. It samples up to `--parents` distinct existing users
(default 2). The newcomer imports their contact links one-way through
`Chat.add`; this creates potential network edges, not live links or learned
UDP routes. Each tick (default 500 ms) flips the same `--toggle` coin for
every joined node. It takes an online node offline or brings an offline node
online with a fresh endpoint. Going offline removes incident links. Both
endpoints must be online before a link can appear (`--link-up`, default .35);
an active link can disappear independently (`--link-down`, default .15).
This is the default `--link-model flapping` scenario. For a comparison,
use `--link-model known`: an invited pair
has a physical edge whenever both endpoints are online. The devices still
need to rediscover their current endpoints and buffers still run through
the real app; the simulator does not inject a UDP route into the app.

Each tick requests a send from each node with probability `--send` (default
.10). The destination is chosen from that node's actual Mesh contacts; an
offline sender can queue a message. The app builds its own routes from UDP
discovery. By default the simulated network drops 20% of offered frames and
adds 20–80 ms one-way latency. Within each tick, presence changes precede
link changes and sends; app pumps and packet callbacks use the virtual clock
as in the fixed-graph mode. Separate random streams drive arrivals, attachment,
presence, link changes, sends and datagrams.

The cohort is frozen at the 1,000th join (offline nodes count). By default
the simulator observes another 60 seconds with a fixed population. Background
traffic, presence, link changes and packet callbacks continue. Only messages
queued during growth are scored. Set `--observe-ms 0` for the historical
cutoff immediately at the target join.

**Primary score: delivery within 30 seconds of first usable direct contact.**
The simulator records when a direct link between the two online devices is up.
Starting at the send time, take the first overlap long enough to carry at least
one packet at the configured minimum one-way latency. If it is already up when
the message is sent and has sufficient time left, start the clock at send. This
is a transport opportunity under the simulated LAN, independent of discovery
success, the random loss draw, or whether the app used the opportunity. The
deadline clock keeps running through subsequent disconnects.

- No qualifying contact observed by cutoff is a separate count.
- First contact less than the configured deadline before cutoff is **censored**, even if
  the message is already observed delivered. All scored messages get a full
  window. The actual delivery and ACK are still in the raw cutoff counts.
- Among messages with a complete window, measure durable delivery and sender
  confirmation separately. The optional message CSV includes the first
  qualifying contact timestamp and delivery category. Send-relative latency
  remains in secondary summary columns for comparability.

`sim/runtime/growth-results.csv` preserves the old send-relative baseline.
`sim/runtime/growth-contact-results.csv` records the historical five-second
score at the growth cutoff, varying `--send .10` and `--send .50`.
`sim/runtime/growth-30s-results.csv` compares the two link models over the
same growth cohort. To rerun it:

```sh
bash sim/runtime/run.sh growth --send .50 --deadline-ms 5000 --observe-ms 0 --link-model flapping \
  --messages-csv /tmp/mesh-original-cohort.csv
for model in flapping known; do
  bash sim/runtime/run.sh growth --send .50 --deadline-ms 30000 --observe-ms 60000 \
    --link-model "$model" --replay-csv /tmp/mesh-original-cohort.csv \
    --messages-csv "/tmp/mesh-${model}-30s.csv"
done
```

Replay preserves sender, receiver, original send time and per-pair
sequence. If the alternate topology has not revealed one of these known
contacts yet, replay imports that contact explicitly. Post-growth sends are
background load and can differ because the address books evolve.

Seed 42, send probability .50: on the exact 2,383 messages scored in the
original five-second comparison, 1,081 met the old deadline and 1,796 met
30 seconds with the same flapping links. Of the 7,432 messages eligible
under both 30-second models, 5,520 were delivered with flapping links and
6,780 with known links. Another 329 messages were eligible only with known
links. This measures a virtual UDP network and does not model HiveMQ or
peer-mediated forwarding.

## Peer mailboxes

`bash sim/runtime/run.sh --relay-self-test` exercises the same peer relay
code as the Android and Windows field builds. Ordinary builds keep the
experiment off. The growth benchmark above remains a comparable direct-only
baseline.

- A sends C up to two encrypted introductions to peers that announced relay
  support. A signs each grant for the specific C, relay and expiry. The grant
  only permits depositing ciphertext addressed to A.
- C can send the ciphertext to B over an available local UDP link (or via
  the existing MQTT transport when enabled). B saves it on disk, including
  across restarts, then acknowledges storage. That acknowledgement does not
  set the chat message to delivered.
- B retries to A. A decrypts and saves the message once, then acknowledges
  receipt to B. B deletes its copy; the sender's normal delivered indicator
  still needs an end-to-end ACK. Introductions are independent of address
  books, and a forwarded packet cannot install B's address as C's.
- A grant expires after seven days; a relay holds a message for at most a
  day. The mailbox is bounded to 64 messages total / 12 per recipient.
  This first version handles one relay hop and keeps the existing
  per-conversation send order.

A sender's count of distinct storage receipts is message-level evidence of
replication among locally known peers. It does not prove global
k-vertex-connectivity, current liveness, independent failure domains or
eventual delivery. A relay needs to meet the sender and then the recipient
before the message expires. A local path certificate describes the paths
whose edges are known within that view; an incomplete or stale view cannot
certify connectivity for the whole graph. The simulation tests explicit
physical B–C and B–A links. It does not turn a referral into a physical
radio or internet link.

For exploratory fixed-graph runs, pass `--peer-relay true`. The output adds
`delivered_via_peer` for messages first saved through a peer mailbox. The
environment schedule (including packet-link and node changes) can be held
fixed by seed. The workload and realized packet-loss draws can still differ
because the app learns contacts and sends additional packets.
