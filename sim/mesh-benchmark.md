# Mesh algorithm benchmark

```sh
bash sim/runtime/run.sh benchmark --self-test
bash sim/runtime/run.sh benchmark > scorecard.csv
bash sim/runtime/run.sh benchmark --nodes 300 --seeds 51,52,53 --scenarios churn > holdout.csv
```

This invokes the Java application core (Chat, Net, PeerRelay) behind a virtual UDP
adapter. Each row is an algorithm, scenario and seed. The current variants are
direct, packed with one advertised relay, and packed with two advertised relays.
Those limits are candidate counts per advertisement, not promises of durable
copies or lifetime limits. Add new algorithms through the same app/network seam;
keep their routing and retry decisions inside the app.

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
the paired deltas vs direct. Compare using matching seeds and separate scenarios;
use additional seeds held out from tuning before accepting an improvement.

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

## Example run

[Example scorecard](runtime/benchmark-v1.csv) uses the default command.

This small run validates comparison and reporting; use the larger sweep and
independent seeds to compare algorithms.

Churn case, mean across seeds 42 and 43 (32 nodes):

| Algorithm | Delivery by 5 s | Delivery by 30 s | UDP payload B / offer |
| --- | ---: | ---: | ---: |
| direct | 0.1949 | 0.6864 | 7,954 |
| packed-1 | 0.1949 | 0.6949 | 13,961 |
| packed-2 | 0.1949 | 0.6949 | 18,729 |

All variants scored 1.0 at 5 and 30 seconds in the stable control. In this
sample the second relay did not improve either deadline; that is not evidence
against redundancy in rare outages or with longer queues.
