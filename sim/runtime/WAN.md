# Internet simulation: do phones stay connected without servers?

**Question.** Phones go offline and switch networks, and there are no servers. If friends can only connect directly, can they still reach each other after a while?

**Answer.** No. In a typical run, after two minutes only 31 of 92 online devices still had a connected friend, although 50 could have had one.

**Does it still apply?** Yes, for direct connections alone. We repeated the run below with the code of version 0.7 and got the same numbers. The app now has two more ways, [mailbox nodes](../../core/MAILBOXES.md) and [public brokers](../../core/RENDEZVOUS.md), which exist to solve this problem. **This simulation does not use them:** it runs the app in local mode, where they are off.

The simulation runs the real [core](../../core/README.md) of the app, with a tiny app, `SimApp`, in place of the messenger. Only the clock and the network are replaced. Each device has its own keys and files.

## How the simulated internet works

- **No servers.** A device can send only to addresses it already knows. Broadcast does not work.
- **Addresses change.** Each time a phone comes online or switches between Wi-Fi and mobile data, it gets a new public address.
- **NAT.** Phones are behind a router or an operator that drops packets nobody inside asked for. There are two kinds. A *cone* NAT lets in packets from an address the phone has written to within the last 60 seconds. A *symmetric* NAT uses a different public address for every destination. Two phones can connect directly only if both have a cone NAT, or if one of them has a public address.
- **Permanent addresses.** 1% of devices have a fixed public address and no NAT, like a home server. They can go offline too, and come back with the same address.
- **Friends.** Each device has about 8, chosen at random. They know each other's keys, but no addresses.
- **Start.** All pairs of friends that can connect are connected. So the simulation shows how fast connections are lost. With `--start-connected false` it starts from nothing.

Half of the phones have each kind of NAT. This is a guess, we have no measurements.

## Running it

You need JDK 17 or newer, or Docker.

```sh
bash sim/runtime/run.sh wan --devices 100 --duration-ms 120000
# without a JDK:
docker run --rm -v "$PWD":/src -w /src eclipse-temurin:17-jdk bash sim/runtime/run.sh wan --devices 100 --duration-ms 120000
```

This took about 40 seconds on a laptop. 300 devices for 6 simulated minutes take about 3 minutes.

## A typical run

100 devices for 2 minutes, seed 42:

- At the start 130 of 384 pairs of friends could connect.
- After 2 minutes 31 of 92 online devices had a connected friend. 50 could have had one if they had known the addresses.
- Devices lost all their friends 25 times and got one back twice.
- 31 of 117 messages (26.5%) arrived.
- Each device sent and received about 224 packets per minute, and the radio never slept.

The reason is simple. In this mode a device keeps the addresses of friends only in memory and forgets them when its own network changes. It has no other way to find them.

## What the report shows

| Section | Meaning |
|---|---|
| Connectivity at the end | Online devices with at least one *live* friend: both have heard from each other within the last 9 seconds. "Possible if addresses were known" is the upper limit |
| Losing and regaining connection | How often a device lost all live friends, and how long it took to get one back. "Never connected" are devices that could not connect to any friend from the start |
| Messages | How many were written, and how many the recipient saved within the limit and by the end |
| Traffic per device | Packets per minute online. "Radio awake" is a rough estimate of battery use: the share of time in which the mobile radio is active, if it stays active for 10 seconds after each packet |
| Packets | What happened to packets. "Sent to an old address" means that the recipient had already moved |

`--samples-csv FILE` writes the connectivity every 5 seconds, and `--messages-csv FILE` every message.

## Options

| Option | Default | Meaning |
|---|---:|---|
| `--devices` | 200 | Number of devices |
| `--permanent-share` | 0.01 | Share of devices with a permanent public address |
| `--cone-share` | 0.5 | Probability that a phone's network has a cone NAT; otherwise it is symmetric |
| `--friends` | 8 | Friends per device, on average |
| `--seed` | 42 | Number of the random run |
| `--duration-ms` | 600000 | How long devices change networks and write messages |
| `--drain-ms` | 60000 | Time after that without new events, so that waiting messages can arrive |
| `--deadline-ms` | 60000 | Limit for "saved within". Not longer than `--drain-ms` |
| `--tick-ms` | 1000 | How often the events below can happen to each device |
| `--offline` | 0.002 | Probability per tick that an online device goes offline |
| `--online` | 0.01 | Probability per tick that an offline device comes back |
| `--switch` | 0.002 | Probability per tick that an online phone switches networks |
| `--send` | 0.01 | Probability per tick that a device writes to a random friend |
| `--hole-lifetime-ms` | 60000 | How long a NAT lets packets in after the phone has written |
| `--loss` | 0.05 | Share of lost packets |
| `--latency-min-ms`, `--latency-max-ms` | 20, 150 | Travel time of a packet |
| `--radio-tail-ms` | 10000 | How long the radio stays active after a packet |
| `--start-connected` | true | Start with all possible pairs connected |
| `--permanent-outage-at-ms` | off | At this time some devices with permanent addresses go offline together |
| `--permanent-outage-share` | 0.5 | How many of them |
| `--sample-ms` | 5000 | How often connectivity is measured |
| `--samples-csv`, `--messages-csv` | – | Files to write |

## The code

- `WanInternet.java`: addresses, NAT, and which packets arrive.
- `ConnectivityTracker.java`: who has a live friend, connected groups, losses and recoveries.
- `MeshWan.java`: devices, friends, events and the report.
- `MeshRuntime.java`: the clock and the list of events, shared with the simulated local network.
