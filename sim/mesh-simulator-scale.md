# Scaling the simulator without hiding protocol cost

There are three different questions: how fast the environment scheduler is,
how much work the protocol does per event, and how much traffic/delivery delay
the real app incurs. Keep separate timers, instrumentation and reports.

## Where the old runner goes quadratic

Let n(t) be the current population, m(t) the sparse candidate edges, Δ the
environment tick, δ=100 ms the app pump, and M the chosen message cohort.

- The dense growth driver costs Θ(sum over environment ticks of n(t)+m(t)),
  even on quiescent links. The app separately visits every created client on
  every pump and active clients scan contacts; this latter scan remains.
  With fixed arrivals r, n(t) ≈ r·t, so just the pump visits total about
  N²/(2rδ) before the observation period. At r=60/s, N=1M: roughly
  83 billion pump calls, plus ~600 million for a 60-second observation.
  Keeping per-node activity fixed during that entire ramp also produces a
  **real quadratic workload**. No scheduler can execute that many submitted
  events in linear time. Compare steady-state runs over a fixed horizon,
  and use separate growth/reconnect traces with stated arrival rates.
- The legacy fixed-topology generator has an n×n matrix and sorts a list of
  all pairs for several graph families. It stays for small tests only.
  Growth uses sparse adjacency. Its storage is O(n+m) before event logs,
  not O(n²); unbounded high degree can still make m quadratic.
- The old oracle filled a length-n array for **every** message, even if its
  destination was adjacent or unreachable. That alone was Θ(Mn). Reuse
  timestamped labels to touch only reached vertices; the exact oracle can
  still visit most of the graph per query. Full-graph worst-case work
  remains roughly O(M·(n + m log m + m·log W)) for at most W windows per
  edge and a standard binary heap, plus window scanning when several short
  windows must be skipped on a lookup. Use an explicit sample budget or
  run a capped oracle pass offline. Storage also grows with recorded
  messages, physical contact windows and queued packet events.
- The app rewrites a whole conversation file on save and calls fsync.
  H single-message appends to one conversation therefore write Θ(H²)
  message records cumulatively. ACK/read saves can repeat the rewrite.
  This is protocol/application overhead, unrelated to network size; use an
  append-only/WAL-backed store with bounded compaction and verify restart
  and durable-ACK semantics before replacing it. The virtual LAN still
  uses real filesystem state, crypto, 16-bit virtual endpoint IDs and rich
  per-node allocations, and the growth CLI caps at 2,000.

## What was implemented

`growth --trial-scheduler sparse` replaces scans for independent Bernoulli
trials with geometric jumps directly to candidate indices. For edge
up/down probabilities use p*=max(p_up,p_down) then accept each sampled edge
with p_state/p*. This preserves the distribution (not the same seed's
individual draws as dense). Presence, link and offer phases retain order.
Pair policies using the same profile, scheduler and explicit workload;
do not compare delivery outcomes from just switching schedulers and seeds.
The known-link restoration profile still deliberately scans candidates.
For fixed degree and fixed horizon both dense and sparse are O(N) if
per-node probabilities are constants; sparse saves work when the event
rate is small. Peak degree and real fan-out still matter. The larger-load
fixture uses capped per-node **outbound** edges; inbound degree can vary.

`growth --oracle true --oracle-max-queries 512` selects a deterministic
uniform sample without replacement over the growth cohort using a separate
RNG. `oracle_evaluated` shows how many sampled messages had a full deadline
window. `oracle_feasible` and excess-latency percentiles then describe that
sample, not the whole cohort. Zero or omitted budget means no sampling.

`scale` runs the **same geometric sampler** in a compact state model
(initial n nodes, 2n candidate edges, CSR adjacency, changing presence and
links, and application offer events). It uses neither the chat runtime nor
the temporal oracle, delivery latency, cryptography, persistence or a global
routing algorithm. An offer with a live physical edge is not a delivery.

```sh
bash sim/runtime/run.sh scale --self-test
bash sim/runtime/run.sh scale 1000000 120 ordinary sparse
bash sim/runtime/run.sh scale 1000000 120 rare sparse
bash sim/runtime/run.sh growth --target 1000 --seed 42 --profile drift \
  --relay packed --send .25 --relay-underlay 2 --background false \
  --trial-scheduler sparse --oracle true --oracle-max-queries 512
```

`ordinary` uses per-tick probabilities .04/.35/.15/.10 for presence flip,
link-up, link-down and offer; `rare` divides each by 100. Ticks are fixed
across population sizes; live topology changes are applied to incident edges.
CSV phase times exclude JVM start and build; report setup separately. Dense
and sparse runs use equivalent distributions, not identical traces.

## Next gate for a million actual protocol clients

Move the production-core retry, route expiry, discovery, and relay tasks
to explicit deadlines and wake the same state machine on packet/queue/link
events. Use one pending timer per purpose with replacement or cancellation;
otherwise dead heap entries can grow with historical churn. A binary heap
gives O(log Q) dispatch for queue size Q; record dispatch, fan-out and
serialization costs separately. Keep the 100 ms semantics where required
by validating against a common deterministic replay, especially equal-time
events, ACK loss and reconnects. A mocked disk/clock must preserve crash
semantics and be checked against real-device persistence tests. Benchmark
the million-node runner over a fixed virtual horizon, with continuous
messages and steady churn; run the oracle on a separate sampled pass.

At minimum, record time per scheduler event and per actual core event,
maximum queue, active and retained state, bytes/logged records, and peak
RSS. A load fixture can catch a simulator quadratic; only a validated
protocol replay and physical device tests can say what happens to messages.

## Measured scheduler results

[Raw counters and sizing sweep](runtime/scheduler-scale-results.csv). Linux,
JDK 21, peak RSS across three runs and median tick loop times
(initialization, verification and compilation excluded). All cases ran 120 ticks:

| 1M nodes, 2M candidates | Dense | Sparse | Candidate visits, dense → sparse |
|---|---:|---:|---:|
| Ordinary | 7.98 s | 7.23 s | 480M → 100.81M |
| Rare | 5.49 s | 0.197 s | 480M → 1.01M |

Peak RSS was ~80 MiB. Candidate visits exclude incident-edge work when nodes
disconnect (also in the CSV). With frequent link churn, geometric sampling
removes ~79% of candidate checks but only ~9% of tick-loop runtime. With rare
events it removes ~99.8% of checks and is about 28× faster. At fixed event
rates per node, scan and sparse runtime still grow with N; do not treat these
ratios as routing throughput or end-to-end app capacity.
