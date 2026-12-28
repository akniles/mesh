# Results: the app in a simulated local network, December 18, 2026

**Questions.** Does a device need more traffic when the network grows? Do more messages arrive if common contacts keep copies?

**Answers.** Traffic per device stayed the same from 100 to 1,000 devices. Copies delivered 1.5% more messages in time and needed more than four times the traffic, so they were not turned on in the ordinary app.

**Does it still apply?** Partly. The runs used version 0.4, before mailbox nodes and before the change in [mesh-route-readiness.md](mesh-route-readiness.md) that sends messages sooner. The conclusion about copies on contacts is still the reason why the app uses [mailbox nodes](../mobile/direct/MAILBOXES.md) instead. The numbers for delivery are outdated.

**What the runs do not show.** They used the real app with its files and encryption, but the network was simulated: a local network without internet, mobile operators or phones that sleep. Many devices were offline on purpose. The numbers are not a forecast for real use.

"Traffic" below means the bytes in UDP packets, including searching for devices, repeats and lost packets, without the headers that the network adds.

## The same number of messages per device

One run for each size. Every device wrote about two messages in 20 seconds. All messages count, also those to devices that were offline.

| Devices | Messages | Saved by the recipient in 1 s | Saved in 5 s | Confirmed to the sender in 5 s | Traffic per device |
|---:|---:|---:|---:|---:|---:|
| 100 | 203 | 12 | 46 | 41 | 9.68 kB |
| 300 | 565 | 32 | 125 | 114 | 9.28 kB |
| 1,000 | 1,979 | 118 | 492 | 437 | 9.40 kB |

With 1,000 devices about 25% of all messages were saved within 5 seconds. Most of the others had no way to arrive in this time: [mesh-path-and-replication.md](mesh-path-and-replication.md) counts how many. Three sizes with one run each do not prove that traffic stays the same in larger networks.

With 100 devices, copies on contacts did not change the result (46 saved, 41 confirmed), while total traffic grew from 0.97 to 2.83 MB.

The method is in [mesh-steady-load.md](mesh-steady-load.md), the data in [steady-app-results.csv](runtime/steady-app-results.csv).

## Copies on common contacts

Three networks grew to 1,000 devices each. The same 25,739 messages were sent with each way of delivery. This table counts what happened within 30 seconds after a message was written.

| Way of delivery | Saved | Confirmed | Traffic |
|---|---:|---:|---:|
| Only direct | 14,527 | 13,899 | 161.9 MB |
| Two copies on contacts (`eager`) | 14,905 | 14,145 | 797.8 MB |
| The same with smaller packets (`packed`) | 14,905 | 14,145 | 696.8 MB |

Smaller packets saved 12.7% of the traffic, and every message arrived at exactly the same moment. Two other variants, `paced` and `compact`, sent less often and changed the delivery times, so they are not compared here. To save computing time, these runs remembered shared encryption keys, which the app does not do. They say nothing about the load on the processor.

The commands are in [README.md](README.md#copies-on-common-contacts), the data in [relay-1000-results.csv](runtime/relay-1000-results.csv).

## A network whose quality changes

In the runs above, links appeared and disappeared with constant probabilities. Here one network also had good and bad periods: in a bad period devices go offline more often, links are rarer and more packets are lost. One run with 8,643 messages for each case, counted within 30 seconds:

| Network | Only direct | With copies (`packed`) |
|---|---|---|
| Constant quality | 4,829 saved, 53.5 MB | 4,976 saved, 232.4 MB |
| Good and bad periods | 3,881 saved, 47.8 MB | 4,017 saved, 189.5 MB |

In the network with bad periods, 8,461 messages could have arrived in time if every device had known the future, nothing was lost, and any device could pass messages on. The app reached 45.9% of these directly and 47.5% with copies. This upper limit is generous. It does not mean that the app could reach it.

```sh
bash sim/runtime/run.sh growth --seed 42 --send .50 --deadline-ms 5000 \
  --observe-ms 0 --link-model flapping --messages-csv /tmp/mesh-nfr-replay.csv
for profile in fixed drift; do
  for policy in off packed; do
    bash sim/runtime/run.sh growth --seed 42 --profile "$profile" \
      --relay "$policy" --relay-underlay 2 --background false --oracle true \
      --replay-csv /tmp/mesh-nfr-replay.csv --profile-csv "/tmp/mesh-$profile-$policy.csv"
  done
done
```

`--profile fixed` is constant quality, `drift` is good and bad periods. In both, a packet sent over the same link in the same millisecond has the same luck, whatever the app does, so the comparison is fair. `--oracle true` calculates the upper limit. The data are in [churn-nfr-results.csv](runtime/churn-nfr-results.csv).

## A million devices, without the app

Two parts of the simulator were tested alone, to see whether they could handle a million devices:

- **The generator of messages** made 1,998,776 messages for a million senders, about two for each. The first 100 senders wrote at the same moments in a network of any size ([steady-load-audit.csv](runtime/steady-load-audit.csv)). No message was delivered in this test.
- **The simulation of the network** ran 120 steps with a million devices and two million possible links in 7.2 seconds, or 0.2 seconds when events are rare, with about 80 MiB of memory. There was no app, encryption, disk or packets in it ([details](mesh-simulator-scale.md)).

A million copies of the real app were never simulated.

## What stayed open

- Delivery on real phones, with different operators and in the background.
- What happens after a device changes its address, and whether there are always short ways between devices.
- Two copies on two devices do not mean that both will not fail together.
- The app saves the whole chat again after every message. This is still so in 0.7: see P2-1 in [ISSUES.md](../mobile/direct/ISSUES.md).
