# Path discovery, send timers and replication

Paired experiments with the actual Java app over virtual UDP. All runs follow
the fixed-load test: 300 clients, 10 s warm-up, 20 s of offers, 5 s drain,
5 s deadline from enqueue, paired packet-impairment draws by directed link
and simulated millisecond. Within each topology and seed, all variants replay
the same sender, recipient and submission time. No production transport
setting was enabled. Results are one or two synthetic seeds per fixture.

## Experiments

- **Direct:** unchanged app path discovery and retries, without relay copies.
- **Current:** after each virtual reconnect reset, tentatively inject the
  current endpoint of an existing contact **only when its directed physical
  link currently works** (checked on a 100 ms pump). This removes both
  discovery and active validation latency from the trial. It has no future
  information and never creates a link. The real app still encrypts, sends,
  receives and persists the message through the existing transport. This is
  a deliberately favorable diagnostic, not a way to implement discovery.
- **Wake:** same hint plus one early send opportunity when the path returns,
  its address changes, or the head of the sender's pending queue changes.
  After that kick the existing retry interval still applies. These settings
  change send times and thus which packet-impairment samples are realized;
  report paired net gains and regressions, not a per-message causal label.
- **One / two relay grants:** ordinary app discovery with packed relay
  protocol, capped at one or two active candidate grants in these homogeneous
  runs. An authorization is not a storage receipt. A grant can later rotate;
  the cap is not a hard lifetime limit on copies. Count actual first saves
  via relay independently from the total delivery and ACK counts.

The **random** physical fixture adds independent shuffled-cycle neighbors to
the social graph. At fixed degree, random extra physical edges seldom connect
two users who share a contact in a large population. The **closure** fixture
instead adds distance-two physical links on one social cycle to make such
meetings possible, without adding address-book contacts. Both keep at most
six physical candidates and four contacts per client. This is a separate
scenario, not a replacement calibration for the prevalence of real triangles.

## Paired cohorts

With the two random-fixture seeds, 400 / 1,130 offers had at least one usable
physical direct contact by 5 s; 63 more had only an optimistic multihop path;
667 had neither. The temporal oracle may use more than one intermediary and
knows the future: it assumes minimum per-hop latency, no loss, no contention,
and may retain across offline periods. Its 463 feasible messages are an
upper reference for this fixture, not a guarantee under the app or the radio.

Use the same physical opportunity cohort when comparing variants within a seed.
Restrict cross-fixture comparison to the pattern, not a numeric causal effect.
UDP payload includes discovery, attempts and broadcast fan-out during the 20 s
measurement plus 5 s drain. It excludes transport headers and WAN services.

## Reproduce

```sh
# Append exactly one variant flag set, as listed below.
bash sim/runtime/run.sh steady --target 300 --seed 42 \
  --profile fixed --trial-scheduler sparse --parents 2 --relay-underlay 1 \
  --steady-underlay random --send .05 --warmup-ms 10000 --measure-ms 20000 \
  --observe-ms 5000 --deadline-ms 5000 --oracle true --messages-csv /tmp/path-messages.csv
```

Compare the defaults with `--path-hint current`, `--path-hint wake`,
`--relay packed --relay-copies 1` and `--relay packed --relay-copies 2`.
Repeat with seed 43 for the random fixture; use
`--steady-underlay closure --seed 42` for the extra relay opportunity fixture.
The `--self-test` for the growth entry tests that live-path hints neither
invent a link nor mark a send delivered, and follow an endpoint replacement.
The standard runtime suite also covers lost ACK, relay restart and one failure
after replication.

## Observed results

[Per-seed paired counters](runtime/path-and-replication-results.csv).
Random fixture, two seeds, 1,130 offers:

| Variant | Saved by 1 s | Saved by 5 s | Sender ACK by 5 s | UDP MB |
|---|---:|---:|---:|---:|
| Direct | 67 | 269 | 238 | 5.71 |
| Current | 71 | 313 | 284 | 4.16 |
| Wake | 222 | 384 | 364 | 4.28 |
| One relay grant | 67 | 269 | 238 | 11.15 |
| Two relay grants | 67 | 270 | 238 | 15.75 |

Current gained 64 on-time saves vs direct and lost 20 others, a net +44.
Wake gained 118 and lost three, a net +115. Direct missed 861 deadlines:
667 had no temporal path, 63 had a temporal path but no physical direct
window, and 131 had a direct window but the app missed the deadline. The
wake diagnostic saved 384 of the 400 with a direct window. That is a
conditioned metric on a synthetic physical trace, not a foreground SLO or
an expected shipping gain. The wake experiment uses privileged current-path
knowledge; validate any real trigger with authenticated proofs and replay.

Closure fixture, seed 42, 565 offers:

| Relay grants | Saved by 5 s | First saved via relay by 5 s | Sender ACK by 5 s | UDP MB |
|---|---:|---:|---:|---:|
| 0 | 119 | 0 | 107 | 2.76 |
| 1 | 122 | 3 | 108 | 5.41 |
| 2 | 124 | 6 | 109 | 7.70 |

In this trace one to two grants adds ~2.29 MB and two net saves by 5 s.
The traffic difference includes repeated introductions and retry attempts;
it is not just the payload size of a second stored copy. This small-sample
short-window result says little about the value of a second durable copy
after a relay crash, or when devices stay offline for minutes. Keep replication
as a reliability objective; evaluate a cheaper protocol that advertises less,
avoids attempts with stale route evidence, and chooses independent relay
failure domains. Measure the safety window after one durable receipt and the
marginal benefit after the second. In parallel use a genuine authenticated
path-recovery or queue-head event to drive an early first attempt rather than
blindly increasing retry frequency.
