# How large a network can we simulate?

**Question.** The simulator in `runtime/` became very slow as the number of devices grew. Is this a problem of the app or of the simulator, and could we simulate a million devices?

**Answer.** Mostly of the simulator, and partly of the app. We made the part that simulates links and presence fast enough for a million devices. The real app cannot be simulated at that size, because every copy of it is checked ten times per second and keeps real files. The limit for `growth` is 2,000 devices.

**Does it still apply?** Yes, as notes for people who work on the simulator. The measurements are from December 2026, with JDK 21 on Linux. The app has changed since then, but the simulator still works the same way.

## What takes time

- **Checking every app all the time.** The simulator lets each app run every 100 ms, even if it has nothing to do. If a network grows to a million devices at 60 per second, this is about 83 billion calls: half a million devices on average, for about 16,700 seconds, ten times per second. This is also why networks of different size must be compared over the same time and not while they grow ([mesh-steady-load.md](mesh-steady-load.md)).
- **Going through all possible links at every step**, even if nothing changes. This is what was improved.
- **Calculating the upper limit.** `--oracle true` looks for the earliest possible arrival of each message through any devices. It used to clear a list of all devices for each message. Now it touches only the devices it reaches. For large runs, check only a sample: `--oracle-max-queries 512`. The report then describes this sample: `oracle_evaluated` is its size.
- **The app itself.** It writes the whole chat to the disk after each new message, so the work grows with the square of the length of a chat. This is a problem of the app, P2-1 in [ISSUES.md](../mobile/direct/ISSUES.md).
- **The oldest simulator** with a fixed set of devices stores a table of all pairs. It is meant for up to 128 devices.

## What was improved

If each of a million links has a small chance to change, most checks find nothing. `--trial-scheduler sparse` calculates instead how many links to skip until the next change (a geometric distribution). The probabilities are the same. The single events are not, so compare two variants of the app only with the same setting. `dense` is the old way.

`run.sh scale` tests only this part: devices, links and moments of writing, without the app, delivery, encryption or disks.

```sh
bash sim/runtime/run.sh scale --self-test
bash sim/runtime/run.sh scale 1000000 120 ordinary sparse
bash sim/runtime/run.sh scale 1000000 120 rare sparse
bash sim/runtime/run.sh growth --target 1000 --seed 42 --profile drift \
  --relay packed --send .25 --relay-underlay 2 --background false \
  --trial-scheduler sparse --oracle true --oracle-max-queries 512
```

A million devices, two million possible links, 120 steps, the median of three runs:

| Events | Old way | New way | Checked links and devices |
|---|---:|---:|---:|
| Ordinary: 4% of devices change per step, links appear with 35% and disappear with 15%, 10% write | 7.98 s | 7.23 s | 480 million → 101 million |
| Rare: 100 times less of everything | 5.49 s | 0.197 s | 480 million → 1 million |

Memory was about 80 MiB. With ordinary events there are so many real changes that skipping saves only 9% of the time. With rare events it is about 28 times faster. Both ways still need time in proportion to the number of devices. All sizes are in [scheduler-scale-results.csv](runtime/scheduler-scale-results.csv).

## What a million real apps would need

- The app and the simulator would have to work with a list of planned moments ("repeat this at 12.4 s") and not check everything ten times per second. The new version would have to produce the same deliveries as the old one on the same events, including lost confirmations and restarts.
- The disk would have to be simulated too, without hiding what happens when a device stops in the middle of saving.
- Time per event, the longest queue, memory and bytes written would have to be reported.

Even then, only tests on real phones can show what happens to messages in real life.
