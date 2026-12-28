# Sending at once when the way is clear

**Question.** The app used to send a new message only at the next tick of a timer, up to 2.7 seconds later, even if it already had a working direct link. What happens if it sends at once?

**Answer.** More messages arrive in time, with slightly less traffic. In a network with many changes, 26% of messages arrived within 5 seconds, compared with 22% before.

**Does it still apply?** Yes. The change is in the app since December 19, 2026 (commit `2c97e71`, method `tick` in `Net.java`). It concerns direct connections in every mode. The numbers were measured in a simulated local network with version 0.4.

## What changed

The app now sends the next message early in two cases: a new message is first in the queue, or a packet from the contact has just shown that the direct link works again or has a new address. When a message is confirmed, the next one can go at once too. Two such early packets to one contact are at least 250 ms apart. Everything else stayed as it was: repeats, searching, packet formats, copies on contacts.

The app uses only what it sees itself. It does not contact more devices than before, so the cost per contact does not grow with the network. Battery and processor use on phones were not measured.

In a small test with an open link, the first two messages arrived after 120 and 420 ms. Before, they needed 2,720 and 3,520 ms.

## Results

Averages over the runs, before → after. "Possible" is the share of messages that could have arrived within 5 seconds if nothing was lost, any device could pass messages on, and all devices knew the future.

| Network | Devices | Delivered in 5 s | Delivered in 30 s | Bytes per message | Possible in 5 s |
|---|---:|---:|---:|---:|---:|
| Many changes, random runs used during the work | 100 | 15.3% → 18.7% | 65.8% → 70.4% | 21,930 → 21,418 | 44.5% |
| Many changes, new random runs | 1,000 | 21.9% → 26.5% | 63.5% → 67.4% | 23,785 → 23,119 | 46.6% |
| Everything online | 100 | 100% → 100% | 100% → 100% | 26,879 → 25,957 | 100% |

When everything was online, delivery within one second rose from 44% to 100%.

Another variant also searched for contacts more often while a message was waiting. In the new random runs it reached 29.4% within 5 seconds, but needed 26,867 bytes per message, so it was not chosen. Faster sending cannot do much more here: in this network more than half of the messages had no way to arrive in 5 seconds.

The data are in [route-readiness-results.csv](runtime/route-readiness-results.csv). `baseline` is the app before the change, `head` after it, and `combined` the variant with more searching. `ready` repeats one of the runs with the final code, with the same delivery.

## How to repeat it

Use commit `2c97e71` for the state after the change, because the app has changed a lot since then. For the state before it, make a second copy of the same commit and replace only `mobile/direct/Net.java` with the one from commit `8b07ad5`.

```sh
bash sim/runtime/run.sh --self-test
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios churn --nodes 100 --seeds 42,43,51,52
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios churn --nodes 1000 --seeds 53,54
MESH_SCORE_CONTACTS=1 bash sim/runtime/run.sh benchmark --scenarios stable --nodes 100 --seeds 42,43
```

Compare rows with the same network, number of devices and seed, and check that their fingerprints are equal ([why](mesh-benchmark.md#how-to-use-it)). `MESH_SCORE_CONTACTS=1` adds columns about the ways that were possible. The app never sees them.
