# Mesh: queue head and route readiness

Baseline: `8b07ad5`. The client now advances an already scheduled direct send
when it has work and either the head sequence changed or an authenticated
datagram refreshed a changed or expired direct route. It does this from its
own observations only. An idle timer can otherwise hold a new send for up to
2.7 s, even when the route is already known. The following head can advance
after its predecessor's end-to-end ACK. Ordinary retry and discovery timers,
both relay candidates, packet formats, and recipient save semantics are
unchanged. An early direct send doesn't start an out-of-schedule broker send.

The extra state is constant per existing contact path. Early data sends are
spaced by at least 250 ms since the last data attempt for that peer; normal
ACK/reply and retry behavior is unchanged. The change neither expands the set
of destinations nor adds a broadcast, lookup, or retry per graph vertex.
For fixed degree and workload per node, there is no new dependence on graph
size. CPU/battery under actual mobile conditions were not measured.

## Reproduce

For identical diagnostic columns, use this simulator with only mobile/direct/Net.java restored from 8b07ad5 in a separate reference checkout. Generate
scorecards separately, then pair by scenario, nodes and seed and require
identical workload and environment fingerprints.

```sh
bash sim/runtime/run.sh --self-test  # candidate only
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios churn --nodes 100 --seeds 42,43,51,52
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios churn --nodes 1000 --seeds 53,54
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios stable --nodes 100 --seeds 42,43
```

The optional evaluator records link intervals separately from the app. It
scores a direct opportunity if a physical window can fit the stated maximum
packet latency; delivery still requires a genuine app save. The temporal
ceiling is more generous: it uses the minimum modeled one-way latency, exact
link intervals, ideal storage/forwarding via any available node, and ignores
loss, congestion, discovery and ACKs. It is an upper bound for this simulated
environment, not Mesh's expected score or a restriction on internet routes
outside the modeled graph. No diagnostic is consulted by the app. Deadline
scores continue to use all offered messages as their denominator.

In a focused warm-path witness, the first two saves moved from 2,720/3,520 ms
to 120/420 ms, with genuine end-to-end ACKs and one save per message. The
larger scorecards measure stable and changing links rather than assuming
that all sends have a known route.

## Paired results

[Raw scorecards](runtime/route-readiness-results.csv), means over seeds.
`head` is the proposed timer change; `ready` reran one holdout seed with the
final source and matched its delivery, ACK and packet-count metrics. UDP byte
counts vary slightly across reruns due to signatures.

| Scenario | Nodes | Delivery at 5s, before → after | At 30s | UDP payload B/offer | 5s physical ceiling |
| --- | ---: | ---: | ---: | ---: | ---: |
| Churn, development seeds | 100 | 0.1531 → 0.1871 | 0.6581 → 0.7041 | 21,930 → 21,418 | 0.4449 |
| Churn, held-out seeds | 1,000 | 0.2191 → 0.2647 | 0.6345 → 0.6743 | 23,785 → 23,119 | 0.4660 |
| Stable control | 100 | 1.0000 → 1.0000 | 1.0000 → 1.0000 | 26,879 → 25,957 | 1.0000 |

Stable 1-second delivery rose from 0.4390 to 1.0000. The optional
`combined` experiment also shortened discovery while a message was waiting
(`850 ms` cadence without another fresh route, and first probe due within
250 ms). It reached 0.2935 at five seconds in the holdout but used 26,867 B per
offer. Only the traffic-saving timer change is selected here. The 0.9 target
requires greater reachability under these churn profiles, independently of
timer tuning.
