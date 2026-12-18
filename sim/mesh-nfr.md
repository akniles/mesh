# Mesh: reliability and scaling acceptance criteria (draft)

## Cost and quality

Optimize simulated wire bytes per submitted message, including control traffic,
failed transmissions, and retries. Compare policies on exactly the same message
requests and network trace, separately for each stress regime and seed. Report
production traffic costs separately: this LAN simulator omits headers and WAN
services. Require equal or better 30 s delivery and ACK rates than the chosen
baseline in each regime before claiming a traffic win. Use paired per-trace
deltas and uncertainty across independent seeds before promoting a policy.

- **Delivery:** durable save at the intended recipient, with duplicate
  suppression. A separate ACK metric requires the sender to learn that fact.
  A relay's durable storage receipt is a third, distinct signal.
- **30 s score from enqueue:** report fraction delivered over all submitted
  messages, and separately among messages whose earliest optimistic physical
  time-respecting path fits within 30 s. Initial engineering gate for the latter:
  ≥95% delivered in each declared supported regime (a target, pending
  calibration with field data); also report the offline/no-opportunity cohort.
  Stop admitting new test messages at 1,000 joins for comparable replay; keep
  network events and retries going for 60 s. Additional load tests must also
  keep admitting messages after growth ends.
- **Latency:** measure time from enqueue and excess over the oracle's earliest
  arrival, separately for save and sender ACK (the current CSV includes p95
  save excess among delivered messages). Include missed deadlines alongside
  percentiles so dropping difficult messages cannot improve the headline.
- **Routing memory:** target O(k + log n) maintained overlay/index records on
  **each** node, O(n(k + log n)) aggregate. Count direct contacts separately
  as O(d); cap pending queues/relay mail by bytes and TTL, and report drops.
  Measure the maximum across nodes and the total, not just the median; the
  current CSV counts sampled in-memory routing records, not heap bytes.
- **Graph update:** after a join or isolated outage, target O(log n) expected
  lookup/RPCs and O(k) overlay neighbor changes under a reachable bootstrap and
  stable links for repair. Report control bytes, touched nodes, local work,
  and worst tails separately. A balanced local index can update a record in
  O(log log n) when it actually contains O(log n) entries; this says nothing
  about distributed repair traffic or recovery time under partitions.
  No full-graph scan or broadcast to every node on the hot path. Measure
  insert, endpoint change, expiry, failure and partition merge separately.
- **Routing time:** target O(log n) forwarding hops after a usable route is
  known in the chosen overlay; measure hop counts and recovery time separately.
  If recovery finishes in R, each hop progresses in B, and queueing is bounded
  by Q, the delivery bound is R + B·H + Q for H hops. This is conditional:
  arbitrary outages, congestion, and unbounded losses can make latency
  unbounded. A reverse path (possibly later) is needed for an end-to-end ACK.

## Stale views and guarantees

Use authenticated endpoint versions (or monotone generations across restarts),
fresh probes and expiry. A node can forward using a recent route and retry via
a different route when it fails. An old advertisement arriving after a new one
must not overwrite it. Keep the old live link during repair where possible.
Evaluate false confidence (believing that a stale route is live), time without
a usable next hop, and time to restore redundancy, not just active edges.

Start with k=2, parameterize for k=5. Two internally vertex-disjoint current
paths certify that losing one internal vertex leaves a path if the ends and
surviving edges remain available. This holds during the repair window; after
a loss, restore redundancy before betting on another loss. Independent link
failure, correlated failures, and stale positive evidence require separate
tests. An incomplete view failing to find a certificate proves nothing.

Compare (1) repair and direct retries, (2) retries with durable independent
relay replicas, and (3) adaptive combinations such as enabling a second
replica only when direct route evidence expires. Retaining at least one
durable copy under the failure model is a storage guarantee; delivery also
requires later usable contacts before expiry and enough time to transmit.
Conditional invariants to test deterministically: a stale endpoint update
cannot resurrect a dead route; a relay receipt cannot mark delivery; duplicate
packets cannot save twice; a single outage after two valid durable receipts
must not lose the message while the other copy survives. Exercise exactly
that one crash, asymmetric ACK loss, sequential contacts, and a correlated
partition and recovery. Sweep O(10²) through O(10³) nodes and larger where
feasible with fixed per-node offered load; measurements can falsify scaling
targets, while upper bounds need an algorithm and a proof.

## Implemented exploratory runner

`--profile fixed` and `--profile drift` pair packet loss and delay by seed,
simulated millisecond and directed link; the same combination gets the same
random draw, even when algorithms emit different numbers of packets. Same-link
packets in one millisecond share fate in this model. Legacy defaults stay
unchanged. Drift uses one common bounded, mean-reverting stress state updated
on environment ticks with persistent quiet/stressed regimes. It raises
online/offline transition probability symmetrically, lowers link-up
probability, increases link-down probability, and raises UDP loss. It does
not change user demand, births, or baseline latency bounds. Trace probabilities
with `--profile-csv FILE`. It models shared stress, not a geographically
correlated outage or real radio contention.

`--oracle true` searches physical link windows in causal order, permits holding
a copy across offline periods, and assumes minimum per-hop simulated latency,
no loss, no contention, and perfect foreknowledge. It is an optimistic
reference, not part of Mesh. It can count A→B then B→C at different times,
when no snapshot has an A→C route. It does not predict whether the app can
discover those links. Inspect `stale_endpoint` and the sampled route/relay
counts; versioning/repair counters and the logarithmic overlay are follow-up
work, not currently implemented. An attempted send to a stale endpoint is
one symptom, not a count of all stale view entries.

Reproduce the 1,000-node experiment (seed 42; use additional seeds for inference):

```sh
bash sim/runtime/run.sh growth --seed 42 --send .50 --deadline-ms 5000 \
  --observe-ms 0 --link-model flapping --messages-csv /tmp/mesh-nfr-replay.csv
for profile in fixed drift; do
  for policy in off packed; do
    bash sim/runtime/run.sh growth --seed 42 --profile "$profile" \
      --relay "$policy" --relay-underlay 2 --background false --oracle true \
      --replay-csv /tmp/mesh-nfr-replay.csv --profile-csv "/tmp/mesh-$profile-$policy.csv"
  done
done
```

`bash sim/runtime/run.sh growth --self-test` tests ordered contact windows, the
deadline boundary, and reproducible drift. `--relay-self-test` on the runtime
tests one-relay delivery after C leaves and A returns, duplicate handling,
and two durable copies with one relay gone.

Raw seed-42 results: [churn-nfr-results.csv](runtime/churn-nfr-results.csv).
Each run replayed 8,643 sends. Fixed: 4,829 → 4,976 delivered by 30 s
(off → packed) and 53.5 → 232.4 decimal MB of UDP payload. Drift:
3,881 → 4,017 and 47.8 → 189.5 MB. Relative to the optimistic physically
possible cohort in drift, the policies deliver 45.9% and 47.5% respectively.
This is one synthetic trace per profile, not a population estimate.
For this replay only, repeated ECDH results for identical key pairs were
memoized locally to reduce runner CPU time; production code and the published
runner are unchanged. Signatures can vary in byte length across runs.
