# How to compare two versions of the app fairly

**Question.** Did a change in the app improve delivery, and what does it cost in traffic?

**Answer.** This benchmark runs the real app in a simulated local network and gives the same devices, the same messages and the same network events to each variant. The result is one table row per variant, situation and random run.

**Does it still apply?** The tool works with the current code. The stored reference below was measured on December 19, 2026, before the app started to send messages sooner ([mesh-route-readiness.md](mesh-route-readiness.md)). Measure a new reference before you compare anything. The app runs in local mode, so mailbox nodes, internet connections and brokers are **not** part of this benchmark.

```sh
bash sim/runtime/run.sh benchmark --self-test
bash sim/runtime/run.sh benchmark > scorecard.csv
bash sim/runtime/run.sh benchmark --nodes 300 --seeds 51,52,53 --scenarios churn > holdout.csv
```

## What is compared

Variants (`--algorithms`):

- `field-main`, the default: the app as in the field test build, where up to two common contacts may keep a copy of a message;
- `standard-main`: the ordinary app in a local network, without such copies;
- `packed-1`, `packed-2`: experiments with smaller packets and one or two copies.

```sh
bash sim/runtime/run.sh benchmark --algorithms field-main,standard-main,packed-1,packed-2
```

Situations (`--scenarios`):

- `stable`: all devices are online, and nothing is lost;
- `churn`: devices go offline and come back, links change, packets are lost, and there are good and bad periods.

The default is 32 devices and two random runs. The network first runs for 10 seconds without messages. Then for 10 seconds each device writes a message with a probability of 10% every half second. After that the network runs for 30 more seconds, so every message has 30 seconds to arrive.

## What the columns mean

**Quality.** `delivery_5s` is the main number: the share of all messages that the recipient saved within 5 seconds after they were written, from 0 to 1. Messages written or received by offline devices count too. `delivery_1s` shows the speed, `delivery_30s` how well the app recovers. `ack_5s` and `ack_30s` count confirmations that reached the sender. Two more columns count only messages between two devices that were online, or with one offline. An empty value there means that there were no such messages.

**Cost.** `udp_payload_B_per_offer` is the number of bytes sent per written message, with repeats, searching and lost packets, without network headers. It is calculated per written message, and not per delivered one, so that dropping messages does not look cheap. `udp_calls_per_offer` counts packets. `p95_udp_payload_B_per_node_min` shows the traffic of a busy device: 95% of devices have less. The `peak_…` columns count records in memory.

## How to use it

1. Decide what delivery you require in 5 and in 30 seconds, for each situation. Among the variants that reach it, take the one with the least traffic.
2. For a change in the app, run the same command on the old and on the new commit.
3. Compare rows with the same situation and seed. The columns `workload_fingerprint` and `environment_fingerprint` must be equal: then messages and network events were the same.
4. Before you accept an improvement, repeat it with seeds you did not use while you were working on it.
5. Commit both tables with the change.

Packets get their delay and their luck from the link and the millisecond in which they are sent. So a variant that sends more packets does not change the luck of the others. Signatures have slightly different lengths each time, so the number of bytes can differ a little between equal runs. The app gets no hints from the simulator.

## The stored reference

[benchmark-main.csv](runtime/benchmark-main.csv), measured with the default command on [commit 2a7f960](https://github.com/akniles/mesh/tree/2a7f960508ecec3cdaeb268ec553fe1a3babcec8/mobile/direct). Each number is the average of two runs.

| Situation | Delivered in 5 s | Delivered in 30 s | Bytes per message |
|---|---:|---:|---:|
| `stable` | 1.0000 | 1.0000 | 28,943 |
| `churn` | 0.1949 | 0.6949 | 21,891 |

[benchmark-v1.csv](runtime/benchmark-v1.csv) has earlier experiments with the variants. Two runs with 32 devices are enough to compare variants. They promise nothing about real phones.
