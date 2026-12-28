# Where is time lost: in finding the other device, or in waiting?

**Question.** In a simulated local network only 24% of messages arrived within 5 seconds. Is this because there was no way to the recipient, because the app did not know the address, or because it waited too long before sending? And would copies on common contacts help?

**Answer.** For most late messages there was no way at all. Where there was a direct link, waiting was the largest loss: with an immediate attempt 384 of 1,130 messages arrived in time, compared with 269. Copies on contacts brought almost nothing within 5 seconds and doubled or tripled the traffic.

**Does it still apply?** The conclusion does, and it led to a change in the app: it now sends at once when it finds a direct link ([mesh-route-readiness.md](mesh-route-readiness.md)). The numbers describe version 0.4 in December 2026. There were only one or two random runs for each case, and mailbox nodes did not exist yet.

## What was compared

Each run had 300 devices, 10 seconds of preparation, 20 seconds in which messages were written, and 5 more seconds. All variants got the same messages, network events and packet losses.

| Variant | What is different |
|---|---|
| Direct | The app as it was |
| Known address | The simulator tells the app the current address of a contact, but only while the link between them works |
| Known address and immediate sending | The same, and the app sends at once when a link returns, an address changes, or the next message is waiting |
| One copy, two copies | The app as it was, and one or two common contacts may keep a copy |

The second and third variants use knowledge that a real app cannot have. They only show how much there is to gain.

There were two kinds of networks. In the **random** one, additional links connect random devices, which rarely have contacts in common. In the **closed** one, additional links connect friends of friends, so that a common contact can really help. In both, a device had at most four contacts and six possible links.

## Results

The random network, two runs, 1,130 messages:

| Variant | Saved in 1 s | Saved in 5 s | Confirmed in 5 s | Traffic |
|---|---:|---:|---:|---:|
| Direct | 67 | 269 | 238 | 5.71 MB |
| Known address | 71 | 313 | 284 | 4.16 MB |
| Known address and immediate sending | 222 | 384 | 364 | 4.28 MB |
| One copy | 67 | 269 | 238 | 11.15 MB |
| Two copies | 67 | 270 | 238 | 15.75 MB |

With immediate sending 118 more messages were in time, and 3 fewer: 115 in total. The known address alone brought 64 and lost 20.

Why 861 messages were late in the first variant:

- 667 had no way to the recipient within 5 seconds, even through other devices;
- 63 had a way only through other devices;
- 131 had a direct link, but the app did not use it in time. 400 messages had such a link in total, and immediate sending delivered 384 of them.

These counts assume that nothing is lost and that devices know the future, so they are an upper limit.

The closed network, one run, 565 messages:

| Copies | Saved in 5 s | Of these first through a copy | Confirmed in 5 s | Traffic |
|---:|---:|---:|---:|---:|
| 0 | 119 | 0 | 107 | 2.76 MB |
| 1 | 122 | 3 | 108 | 5.41 MB |
| 2 | 124 | 6 | 109 | 7.70 MB |

This was a small test over a short time. It does not show how useful a second copy is when the device with the first one breaks, or when people are offline for minutes or hours.

The data are in [path-and-replication-results.csv](runtime/path-and-replication-results.csv).

## How to repeat it

```sh
bash sim/runtime/run.sh steady --target 300 --seed 42 \
  --profile fixed --trial-scheduler sparse --parents 2 --relay-underlay 1 \
  --steady-underlay random --send .05 --warmup-ms 10000 --measure-ms 20000 \
  --observe-ms 5000 --deadline-ms 5000 --oracle true --messages-csv /tmp/path-messages.csv
```

This is the first variant. For the others add one of these: `--path-hint current`, `--path-hint wake`, `--relay packed --relay-copies 1`, `--relay packed --relay-copies 2`. Repeat with `--seed 43` for the random network. For the closed one use `--steady-underlay closure --seed 42`.
