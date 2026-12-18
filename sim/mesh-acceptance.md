# Mesh acceptance plan: 8 billion accounts

**Status:** proposed release gates, not measured capacity. Passing gives evidence
inside a stated deployment and failure model. Claims outside that model require
another test or proof. Keep the 1,000-node simulator for regressions; it exercises
the application but currently omits WAN routing, contention, and phone sleep.

## 1. Product contract

Two separate facts: **delivered** means durably stored once at the recipient;
**confirmed** means a valid end-to-end ACK reached the sender. A relay storage
receipt proves neither fact. Track user-visible display and notification latency
on devices separately from durable receipt.

Start with these engineering targets for small one-to-one text messages at the
declared load. Recalibrate on field traces without changing denominators mid-run.

| Cohort | Start | Proposed gate |
|---|---|---|
| Warm: both foreground and a validated usable path at enqueue | Sender enqueue | ≥95% stored by 1 s; ≥99.9% by 5 s; report ACK at the same deadlines separately |
| Cold: both foreground, known identity, no usable cached endpoint; supported physical access/rendezvous | Sender enqueue | ≥95% stored by 2 s; ≥99% by 5 s |
| Handover: recipient or sender obtains working internet after a Wi-Fi/cellular change | Independent recovery probe, with both apps runnable | ≥95% of queued messages stored by 5 s, ≥99% by 15 s; also report full enqueue-to-save time and queue drainage |
| Offline / background | Enqueue for product reporting; separate clock from first usable contact or supported wake | No false delivery; durable retention under the stated replica and queue contract. Report eventual delivery and first-contact delay; **30 s** is a recovery observation point, not the live-chat SLO. |

Define cohort membership from fixture/independent network and OS observations,
before inspecting Mesh results. Keep failures to discover a route in the
denominator. All sends, including offline time, rejections and expiry, also
appear in a separate product report. To assess a 0.1% tail, collect enough
samples across independent devices/networks and time blocks. Report uncertainty
by scenario, not by treating messages from one outage as independent.

## 2. Functional acceptance: deterministic event scripts

Execute against the actual Mesh core with a virtual clock, real persistence and
crypto, independent one-way links, explicit endpoint addresses and schedulable
packet loss/reordering. Every script asserts durable state, sender state, time,
control bytes, payload bytes and bounded outstanding work. Save the minimal
seed and ordered events on failure.

| Scenario | Expected behavior |
|---|---|
| **Stale endpoint after handover.** A knows B at E1. B switches to E2. An old advertisement for E1 is delivered after E2. Queue a message before discovery and another during repair. | Resolve B by stable identity via an available bootstrap/discovery path, validate E2, deliver both once within the handover budget. Reject rollback to E1; unrelated chats progress. Run the reverse migration and all address changes across process restart. |
| **ACK lost after durable save.** Drop recipient→sender traffic after save; retry; restart both sides before restoring the reverse path. | One durable record and one UI message per ID; sender stays unconfirmed during the outage. A retry or receipt exchange repairs sender status after reverse connectivity returns. A blocked chat cannot starve independent chats. |
| **Sequential contact.** C contacts B, then C disappears; only later B contacts A. A previously authorized storage. | Deliver to A while C is still offline; optional later ACK to C after it returns. Reverse the order of contacts with no second opportunity: remain queued/expire explicitly. Run with B restarted after sending its storage receipt. |
| **One failure, k=2.** Construct two independently usable internal vertex-disjoint paths between A and C; remove one internal vertex and keep surviving edges usable. Separately crash one replica after two durable receipts. | Route over the surviving path; bound time/traffic to rebuild redundancy once an admissible replacement exists. In the replica case, preserve one valid copy, then deliver after a usable contact. Missing links, sleeping endpoints, and two failed relays are a different failure envelope. |
| **Partition and merge.** Two communities lose all crossing links; stale views and retries continue; then reconnect. | No false route/delivery guarantee, bounded retries and queues; merge safely and resume within the stated repair conditions. Test a graph with disconnected cycles that look valid in local neighbor tables. |
| **Queue/retention.** Cold recipients return together; one sender is very hot; introduce sustained overload then stop it. | Accepted messages meet declared retention unless explicit expiry/failure is reported. Admission is bounded; no silently acknowledged loss, runaway retries or starvation of unrelated recipients. Check expiry/cleanup and behavior after restart. |
| **Identity and isolation.** Reuse an endpoint for a different key; duplicate or replay old routes, receipts and messages; let a non-contact relay receive a ciphertext. | No false route or receipt confirmation, no duplicate durable save, no plaintext or unsolicited address-book contact at the relay. |

Use bounded exhaustive interleaving exploration for 3–4 nodes and two messages
within explicit event budgets (drop, delay, duplicate, one crash/restart,
partition/merge). Check invariants in every checked state; check liveness only
when delivery/ACK links eventually offer enough service. Replay witness traces
against the implementation. A passing model without correspondence to the
implementation is insufficient.

The reference for store-and-forward is a [time-respecting path](https://arxiv.org/abs/1012.0009):
A→B and B→C need usable windows in that order. The existing optimistic oracle
ignores loss and contention. Use it to classify misses, not to exclude them from
the product metric. For exact small scripts, also compute earliest arrival under
the scripted one-way schedule and per-hop transmission duration.

## 3. Topology and algorithmic scaling gates

Before scale runs, require a bound stated in terms of **n** (participating nodes
in the claimed index scope), **k** (start 2), **d** (direct contacts on the phone),
and admitted backlog. Name all placement/liveness assumptions and distinguish
expected, amortized and worst-case costs. The required proof includes:

- Routing state at most O(k + log n) per node and O(n(k + log n)) in aggregate;
  separate O(d) contacts, payload queues, dedup and pending receipt state with
  their own retention/byte bounds. Include offline/recently removed nodes,
  expired state and repeated handovers. Show what bounds hot owners/shards,
  rather than hiding routing state in a rendezvous server or relay.
- O(log n) expected lookup RPCs and O(k) overlay-neighbor changes in a stable,
  reachable overlay for a join/isolated repair. Account for all fan-out,
  retries, refresh and rebuild costs. Bound steady-state control traffic at
  fixed per-node churn; partitions/merges have their own measured recovery
  and peak traffic budgets. A sequential repair with fresh peers is a
  different case from replacing many neighbors during correlated churn.
- O(log n) admissible forwarding hops where the overlay is healthy.
  k-connectivity alone does not imply short routes: a cycle is 2-connected
  and can require linear hops. Provide conditions for usable short paths,
  transport progress and return ACKs. An unrestricted physical graph can
  itself force linear hops. No finite global deadline under arbitrary
  partitions or unbounded loss.

Sweep actual-core runs at 100, 1,000 and 10,000 (expand the runner cap first);
larger runs may use a lightweight model only after calibrating it against the
same traces and counters on overlapping sizes. Hold per-node demand, churn
and physical-degree model fixed; observe steady state for the same virtual
duration and test ramp and drain separately. Also sweep cohort availability,
average/maximum contact degree, size of failure domain and message mix. Report
max per-node routing records/bytes and total, p95/p99/max touched nodes,
RPCs/control bytes per graph update, hops per delivered message, idle bytes
and wakeups per minute, and queue age. Flag budgets on the hottest node/shard
and idle traffic; median alone does not pass.

Use chains and cycles as negative controls; add clustered regions, carrier/NAT
domains, skewed contact degree and skewed traffic, and lost bridge nodes. Keep
the social graph, physical reachability and a client's knowledge separate.
Replay abrupt handovers, one-way paths, outage/restoration and synchronized
reconnects. Then run seeded mean-reverting drift and geographically correlated
outages with held-out seeds. Same traffic and network impairment schedule for
each policy. Require equal or better declared delivery/ACK deadlines before
minimizing all bytes per offered message. Also report bytes per success and
background traffic per idle device. Worsening an outage cohort cannot be hidden
by an average win.

## 4. Turn 8 billion accounts into a testable capacity envelope

Example planning envelope, not user predictions: 8B registered, 800M daily
active, 400M concurrent at peak (5% of all accounts), 20 texts per daily active
user gives ~185k messages/s daily average, ~926k/s at 5× mean. Track 8B identity
records if the architecture owns a global index; size active connections and
per-hop/per-copy traffic separately. Sweep active share and one large domain
reconnecting: 40M clients over 60 s is ~667k reconnects/s *before* retries. Add a
flash burst rather than relying on a smooth mean. Even 100 bytes of total
keepalive payload per active client per 30 s is ~1.33 GB/s aggregate at 400M online,
before transport overhead. Set and test limits for the actual service and
phone budgets, including wakeups, plus reserve for a shard/region failure.

For every shared service the design needs (bootstrap, rendezvous, relays,
push, registry), measure throughput per correctly sized shard at the latency
gate, state bytes, skew, regional failover, requests per client, and amplification
on reconnects/retries. Demonstrate horizontal scaling with increasing shard
counts and realistic skew, high-percentile utilization headroom, admission
control and bounded backlogs during failures. Size to the observed bottleneck;
multiplying a one-host result by the shard count is insufficient unless the
measured shard scaling and dependencies support it.

Verify on actual phones over Wi-Fi/cellular across carriers, IPv4/IPv6 and NAT
types, across regions, with app foreground/background/terminated and Doze.
Include the case when a direct path cannot be established at all. [ICE](https://www.rfc-editor.org/rfc/rfc8445.html)
documents direct connectivity checks and relayed candidates; [Android
Doze](https://developer.android.com/training/monitoring-device-state/doze-standby)
can defer network access. Neither is exercised by virtual LANs. Record separate
spans for endpoint discovery/probe, waiting for a retry, relay queue/service,
network transit, validation and durable save, and receipt return. For paths
raced in parallel, attribute latency on the critical path. That distinguishes
slow forwards from idle waiting; faster packet forwarding cannot fix a
seconds-long discovery delay.

**Evidence needed to make the capacity claim:** bounded-state and conditional
delivery arguments, deterministic and randomized regression results, a calibrated
scaling curve (including capacity/failover for shared dependencies), and
multi-carrier phone measurements meeting the same latency contract. No claim
of arbitrary worldwide reachability or eight billion simultaneously online.

**First implementation:** (1) 3-node script with E1→E2 and a late E1 update,
(2) ACK-loss/restart script with separate save and confirmation clocks,
(3) sequential-contact script with exactly one surviving authorized copy.
Fix failures before optimizing traffic; then run the first scale sweep.

See [million-node simulator scaling](mesh-simulator-scale.md) for audited hot loops and scheduler results.

Use the [fixed-load steady runner](mesh-steady-load.md) for scaling the real-core workload.
