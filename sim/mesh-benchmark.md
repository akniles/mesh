# Mesh algorithm benchmark

```sh
bash sim/runtime/run.sh benchmark --self-test
bash sim/runtime/run.sh benchmark > scorecard.csv
bash sim/runtime/run.sh benchmark --nodes 300 --seeds 51,52,53 --scenarios churn > holdout.csv
```

## Baseline

The default command scores **field-main**: the current Java client core with
the same `Chat.enableRelay()` call and untouched relay settings as the Android
and Windows **Mesh Field Test** builds. At the pinned baseline, clients
advertise up to two potential relays and use the default relay frame format.
A relay candidate can hold a sealed copy; a candidate does not imply a
durable copy, delivery, or a lifetime limit. Direct delivery remains enabled.

Each row represents one algorithm, scenario and seed. The regular builds
do not enable peer relay; to test their LAN-only behavior, select
`standard-main`. The packed encoding and capped candidate counts are
experimental variants; opt in explicitly:

```sh
bash sim/runtime/run.sh benchmark --algorithms field-main,standard-main,packed-1,packed-2
```

The benchmark uses virtual UDP with internet mode off for all variants.
It runs the protocol code, not the Android/Windows app UI or transport stack.

## Score

The primary quality coordinate is **delivery_5s**, in [0, 1]: the fraction of all
offered messages saved by the recipient within 5 seconds of the user's send.
The clock starts at enqueue, including sends made offline. Every offer gets a
full 30-second observation window, so there is no end-of-run censoring. Give
**delivery_1s** for interactive speed and **delivery_30s** for recovery. The origin's
end-to-end ACK is scored separately at 5 and 30 seconds; relay custody receipts
are not deliveries or end-to-end ACKs.

The two endpoint availability slices use availability at send. They answer
different questions from the global score and never change its denominator.
A blank slice has no offers; it is not zero. Both endpoints online says nothing
about whether a route exists or has been discovered.

## Costs

- `udp_payload_B_per_offer`: UDP payload bytes emitted per user offer in the
  measurement window and drain, including retries, discoveries, relay protocol,
  keep-alives and attempts that never get through. A broadcast counts once at
  the application's UDP boundary, regardless of neighbor count. Includes
  application framing; excludes IP, radio/MAC overhead and retransmissions below UDP.
- `udp_calls_per_offer`: calls at that same boundary per offer.
- `p95_udp_payload_B_per_node_min`: 95th percentile across nodes of their mean
  per-minute byte rate over measurement plus drain, not a burst-rate percentile.
- `peak_routing_records_per_node` and `peak_mail_entries_per_node`: sampled
  peak counts at app pumps, not memory bytes, disk traffic or CPU cost.

The primary cost is input-normalized so it does not reward quietly dropping
demand. To select a policy, set the minimum delivery_5s and delivery_30s on
each required scenario, then minimize udp_payload_B_per_offer among policies
that meet both. Before setting those thresholds, keep both coordinates and use
the paired deltas vs field-main. Compare using matching seeds and separate scenarios;
use additional seeds held out from tuning before accepting an improvement.
For an actual client-code change, run the default command on the pinned base
and candidate commits with the same arguments. Join rows by scenario and seed
and check both fingerprints before comparing delivery and costs. Commit the
paired scorecards alongside the change so the reference cannot drift.

## Pairing and isolation

- Warm-up is 10 seconds. Default demand is independently sampled per
  node at probability 0.10 per 500-ms slot for 10 seconds, from a fixed
  pre-generated contact graph, followed by 30 seconds of drain without new offers.
  Demand per node is independent of total graph size.
- `stable` has no churn or loss; `churn` has seeded online/offline transitions,
  changing links, drifting stress and losses. Both use the same sparse
  triangle-closure graph design and 20–80 ms virtual propagation. The churn
  fixture is synthetic and deliberately separate from field calibration.
- Each algorithm receives the same initial contacts, timed offers and network
  changes. The benchmark checks the workload fingerprint (including endpoint
  online status at send) and environment fingerprint (initial contacts/topology,
  link and device events, and loss profile). The transport assigns latency
  and loss by directed link and simulated millisecond. Changing when a packet
  is sent can therefore change its fate, but sending extra packets does not
  consume unrelated random draws.
  Real client identities and signatures are randomized; exact packet byte sizes
  can vary slightly across repeats even when schedules match.
- The simulated world owns physical reachability and address changes. The app
  sees only its own network state, initial contact invites, and packets that reach it.
  The benchmark entry point accepts neither path hints nor an oracle, and rejects
  replay imports. It observes application save and ACK state after delivery.
  The older diagnostic runs in MeshGrowth are separate from this scorecard.

This benchmark currently models a LAN-like packet adapter. It does not model
NAT, mobile OS background scheduling, shared link queues, or filesystem latency.
It scores the actual protocol under the stated scenarios; scaling and the
effect of replication on a congested uplink need separate scenarios.

## Pinned baseline

[Field Test scorecard](runtime/benchmark-main.csv) was measured with the default
command, using [the app code at 2a7f960](https://github.com/akniles/mesh/tree/2a7f960508ecec3cdaeb268ec553fe1a3babcec8/mobile/direct).
This baseline and the earlier [variant-only experiments](runtime/benchmark-v1.csv)
are small runs with two seeds, suitable as starting points for paired
comparisons. They are not mobile delivery guarantees.

| Scenario | Delivery by 5 s | Delivery by 30 s | UDP payload B / offer |
| --- | ---: | ---: | ---: |
| stable | 1.0000 | 1.0000 | 28,943 |
| churn | 0.1949 | 0.6949 | 21,891 |

Each value is the mean of the per-seed score for the corresponding scenario.
