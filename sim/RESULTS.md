# Mesh: verified results and open limits

This records the December 18, 2026 experimental snapshot. The application
benchmarks run the actual Java Mesh core, including its protocol and local
persistence, over simulated UDP. The million-node runs measure the network
scheduler and the workload generator separately. No internet-scale delivery
or capacity claim follows from these runs.

## Fixed load per node: actual application

One seed, fixed sparse contact/radio graph per size, 10 s warm-up, 20 s of
offers, 5 s drain. About two text messages per sender. The entire offered
cohort is scored from enqueue; it includes offline endpoints. UDP bytes include
protocol traffic, broadcast fan-out and datagrams dropped after emission;
they exclude WAN/L2/IP overhead. The byte window is measurement plus drain.

| Clients | Offers | Saved by 1 s | Saved by 5 s | Sender ACK by 5 s | Mean UDP payload per client |
|---:|---:|---:|---:|---:|---:|
| 100 | 203 | 12 | 46 | 41 | 9.68 kB |
| 300 | 565 | 32 | 125 | 114 | 9.28 kB |
| 1,000 | 1,979 | 118 | 492 | 437 | 9.40 kB |

Direct-only cases. At 1,000, 24.9% of all offered messages were saved within
5 s. This mixed-availability cohort is not the proposed foreground/warm
cohort in the acceptance plan. It does not show that live-chat latency goals
are met. These measurements show similar per-device traffic for three sizes
on this fixture, not an asymptotic or production guarantee. On the exact
100-client workload, packed relays also saved 46 and ACKed 41 by 5 s,
while bytes increased from 0.97 to 2.83 MB.

[Method and rerun commands](mesh-steady-load.md) · [Raw CSV](runtime/steady-app-results.csv)

## Relay and churn: separate growth benchmarks

Three seeds grew to 1,000 clients each and replayed the same 25,739 offers
across policies. With a 30 s enqueue-relative deadline:

| Policy | Saved | Sender ACK | Simulated UDP payload |
|---|---:|---:|---:|
| Direct-only | 14,527 | 13,899 | 161.9 MB |
| Eager two-copy relay | 14,905 | 14,145 | 797.8 MB |
| Same schedule, smaller packed packets | 14,905 | 14,145 | 696.8 MB |

Packing saved 12.7% vs eager at identical delivery/ACK timestamps. Packed
still cost ~4.3× direct traffic for 378 additional on-time saves, about
1.47 percentage points. Packet byte totals can vary slightly with signature
length. This replay used local ECDH memoization for identical key pairs to
speed up the experiment; it was not a CPU-throughput test and the app does
not use that benchmark cache.

In the separate one-seed changing-network replay (8,643 offers), direct →
packed moved 30 s saves from 3,881 to 4,017 and traffic from 47.8 to 189.5 MB.
The optimistic physical-path oracle found 8,461 potentially reachable within
30 s; it assumes minimum latency, no loss, no contention and advance knowledge
of future contacts. It is an upper reference for that scenario, not the
protocol's view or a measure of WAN reachability. Neither relay comparison
justifies enabling it by default.

[Relay replay CSV](runtime/relay-1000-results.csv) · [Changing network CSV](runtime/churn-nfr-results.csv) · [Model details](mesh-nfr.md)

## One million: isolated model measurements

- **Workload generator:** 1,998,776 offers across 1M senders in 40 slots.
  Mean ≈2 per sender; the first 100 senders retained the same offer-time
  fingerprint across 100, 300, 1,000 and 1M. No delivery was simulated by
  this workload audit.
- **Network scheduler:** 1M nodes, 2M candidates, 120 ticks. For ordinary
  event rates, median tick-loop times were 7.98 s dense and 7.23 s sparse;
  for rare events, 5.49 s and 0.197 s. Peak RSS about 80 MiB. This fixture
  excludes application instances, crypto, disk, routing and packet delivery.

[Load audit](runtime/steady-load-audit.csv) · [Scaling method](mesh-simulator-scale.md) · [Scheduler CSV](runtime/scheduler-scale-results.csv)

## What is still open

- Scripted checks exercise durable relay delivery across restarts, one failed
  replica, and delayed/lost ACKs. They do not establish end-to-end availability
  across carriers or mobile OS background behavior.
- Stale endpoint repair, guaranteed short paths, and operating at k=2 during
  churn remain acceptance criteria. Two durable copies alone do not prove
  k-vertex-connectivity or independent failure domains.
- The full runner still pumps all clients periodically and the client
  rewrites conversation history on save. The sparse event sampler and bounded
  oracle reduce test overhead; a million real-core clients, hardware phone
  latency and 8-billion-account deployment capacity remain unverified.

[Proposed acceptance tests and latency budgets](mesh-acceptance.md)

## Follow-up diagnostic

[Current path hints, send timing, and one versus two relay grants](mesh-path-and-replication.md) isolate discovery and retry scheduling on paired traces at 300 clients.
