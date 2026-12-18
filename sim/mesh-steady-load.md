# Fixed load per node

Use the steady runner for network-size comparisons. Keep the growth runner
for join/recovery experiments where arrival rate and elapsed growth are the
variables being studied.

Each run starts with N already registered phones in the actual Java Mesh core.
Two separately seeded structures specify address-book contacts and physical
candidate links. Social edges come from independent shuffled cycles; extra
layers add physical neighbors but do not add contacts. Each layer contributes
at most two neighbors per node, so for the example below every phone has at
most four known contacts and six physical candidates. This randomized sparse
fixture is a starting point for isolating scale, not a model of social
communities, geographic partitions or hubs. Reachability still changes even
between contacts. It is not inferred from having someone's invite.

A phone gets its own seeded geometric offer clock, keyed by stable virtual
node ID and seed only. For each of S slots it has probability p of issuing
exactly one message, to one of its original known contacts. The entire
offer-time sequence for a phone is **identical** at different network sizes
with the same seed and S. Destinations can differ as the population changes.
For the same size, topology, seed and measurement parameters, destination,
time and sender are the same across protocol variants. Offers while offline
enter the actual client queue and are counted. The model generates at most
S messages per node and expects p×S per node, so expected aggregate offered
messages are O(N) at a fixed horizon. A phone has at most one future offer
scheduled; the runner never sends to every other node.

Example: 10 s warm-up, 20 s measurement with 40 half-second slots and .05
probability per slot (two expected messages per phone), followed by 5 s
of network events/retries and no new offers. 5 s delivery and ACK are measured
from enqueue, on the full cohort. Warm-up emits background protocol traffic
but there are no user messages then. The per-node wire p95/max covers
measurement **plus drain** and includes discovery, retries, relays, broadcasts
and loss before receive; it excludes IP/link-layer overhead. This detects a
protocol amplification even though the input generator holds load constant.

```sh
# Exact app; sufficient observation to score the last workload slot.
for n in 100 300 1000; do
  bash sim/runtime/run.sh steady --target "$n" --seed 42 \
    --profile fixed --trial-scheduler sparse --parents 2 --relay-underlay 1 \
    --send .05 --warmup-ms 10000 --measure-ms 20000 --observe-ms 5000 \
    --deadline-ms 5000 --messages-csv "/tmp/mesh-steady-$n.csv"
done

# Exactly the same input generator, run without virtual phones.
bash sim/runtime/run.sh load-audit 1000000 40 .05 42
```

[Measured app runs](runtime/steady-app-results.csv).
[Workload audit through 1M senders](runtime/steady-load-audit.csv). The audit
verifies the input schedule at scale only; it does not simulate delivery on
a million app instances. Grow the steady size sweep independently of duration,
degree, message probability and impairment model, then introduce correlated
churn and skew as distinct tests.

## The 83 billion estimate

Those were calls to the old global client pump, not messages measured on the
wire. Ramping at r=60 births/s takes approximately N/r seconds. The average
population across that ramp is N/2. With 10 pumps/second the cost is
10 × N²/(2r) ≈ 83.3 billion phone polls for N=1M, before the observation period.
At fixed duration the global-pump count is linear in N; it is still wasted
work when many clients have no event. This change fixes offered-load
comparability and doesn't remove the core's periodic pump. See
[million-node scheduler scaling](mesh-simulator-scale.md) for remaining costs.
