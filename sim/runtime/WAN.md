# Internet simulation: do phones stay connected?

This simulation runs the real Mesh Direct code (`Chat`, `Net`, `Identity`) on
a fake internet. It answers one question: **when phones go offline and switch
networks, can friends still reach each other?**

Only the clock and the network are fake. Each simulated phone runs the same
code as the Android and Windows apps, with its own keys and files on disk.

## How the fake internet works

- **No servers.** No broadcast, no MQTT broker, no STUN. A phone can send only
  to addresses it already knows.
- **Addresses change.** Each time a phone comes online or switches networks
  (Wi-Fi ↔ LTE), it gets a new public IP and port.
- **NAT.** Each time a phone connects, its new network gets one of two NAT types:
  - *cone*: one external port, and a packet gets in only from an address the
    phone has recently sent to;
  - *symmetric*: a different external port for every destination.

  A hole in the NAT closes after 60 s without outgoing packets. Two phones
  can open a direct path only if both are behind cone NATs, or if one of them
  has a public address.
- **Permanent addresses.** 1% of devices have a fixed public IP and no NAT,
  like a home server. They can still go offline, and they come back on the
  same address.
- **Friends.** Every device has about 8 friends, picked at random. Friends have
  exchanged links in person, so each one knows the other's key. A link has no
  address in it.
- **Start.** By default the network starts connected: every pair of friends
  that can get through their NATs already knows each other's address. This
  shows how fast the connections fall apart. Set `--start-connected false` to
  start from nothing.

The share of cone vs. symmetric NAT (50/50 by default) is a guess. We don't
have field data yet.

## Running it

You need JDK 17 or Docker:

```sh
bash sim/runtime/run.sh wan --devices 100 --duration-ms 120000
# or, without a local JDK:
docker run --rm -v "$PWD":/src -w /src eclipse-temurin:17-jdk bash sim/runtime/run.sh wan --devices 100
```

300 devices for 6 simulated minutes take about 3 minutes.

## Reading the output

| Section | What it means |
|---|---|
| Connectivity at the end | Online devices that have at least one *live* friend, meaning both apps have heard from each other in the last 9 s. "Possible if addresses were known" is the upper bound: pairs whose NATs would let them through. |
| Losing and regaining connection | How often a device that had a live friend lost all of them, and how long it took to get one back. "Never connected" are devices with no punchable friend at the start. |
| Messages | Messages sent during the run, and how many the recipient saved within the deadline and by the end. |
| Traffic per device | Packets sent and received per online minute. "Radio awake" is the share of online time the cellular radio stays in its high-power state, assuming it stays awake 10 s after each packet. This is a rough estimate of battery cost. |
| Packets | Where packets went. "Sent to an old address" means the recipient had already moved. |

`--samples-csv FILE` writes the connectivity numbers every 5 s.
`--messages-csv FILE` writes every message.

## What the current client does (December 2026)

A typical run with 100 devices for 2 minutes:

- 130 of 384 friend pairs can connect at the start.
- After 2 minutes, only 31 of 92 online devices still have a live friend,
  out of 50 that could.
- Devices lost all their friends 25 times and got one back twice.
- Each device sends and receives about 225 packets per minute, and the radio
  never sleeps.

This is expected. The client keeps friends' addresses only in memory. When
its own network changes, it forgets all of them, and it has no other way to
find them. Without broadcast and the broker, it cannot reconnect.

This is the baseline that a real address discovery protocol has to beat.

## Options

| Option | Default | Meaning |
|---|---:|---|
| `--devices` | 200 | Number of devices |
| `--permanent-share` | 0.01 | Share of devices with a permanent public address |
| `--cone-share` | 0.5 | Chance that a phone's network has a cone NAT; otherwise symmetric |
| `--friends` | 8 | Friends per device, on average |
| `--seed` | 42 | Random seed |
| `--duration-ms` | 600000 | How long devices change networks and send messages |
| `--drain-ms` | 60000 | Extra time at the end with no new events, so queued messages can arrive |
| `--deadline-ms` | 60000 | Delivery deadline for the "saved within" count |
| `--tick-ms` | 1000 | How often each device rolls for the events below |
| `--offline` | 0.002 | Chance per tick that an online device goes offline |
| `--online` | 0.01 | Chance per tick that an offline device comes back |
| `--switch` | 0.002 | Chance per tick that an online phone switches networks |
| `--send` | 0.01 | Chance per tick that a device writes to a random friend |
| `--hole-lifetime-ms` | 60000 | How long a NAT hole stays open without outgoing packets |
| `--loss` | 0.05 | Packet loss |
| `--latency-min-ms`, `--latency-max-ms` | 20, 150 | One-way delay, uniform |
| `--radio-tail-ms` | 10000 | How long the radio stays awake after a packet |
| `--start-connected` | true | Start with punchable friend pairs already connected |
| `--permanent-outage-at-ms` | off | At this time, take down permanent devices all at once |
| `--permanent-outage-share` | 0.5 | Share of permanent devices that go down in that outage |
| `--sample-ms` | 5000 | How often connectivity is measured |
| `--samples-csv`, `--messages-csv` | – | Output files |

## Code

- `WanInternet.java`: addresses, NAT, and packet delivery.
- `ConnectivityTracker.java`: who has a live friend, connected groups, and losses and recoveries.
- `MeshWan.java`: the scenario (devices, friends, churn, messages) and the report.
- `MeshRuntime.java`: the shared event loop. `World.underlay` swaps its LAN model for the internet above.
