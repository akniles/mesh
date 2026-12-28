# The model: which way of delivering messages works without servers?

This simulator compares algorithms for delivering messages between friends when there are no servers. Phones sleep, change networks and are often offline, and someone hostile may take part. It is for people who choose or improve the way Mesh delivers messages.

**The answer so far.** Leaving a message on several devices that can be reached from the internet works best. With five such devices about 99% of messages arrive on time, and all arrive in the end. No algorithm reaches our targets yet: 99.9% on time and at most 2% of a phone's battery per day. The [mailbox nodes](../../mobile/direct/MAILBOXES.md) of the app are based on these results.

**Does it still apply?** Yes, this is the current research. But the conditions are invented, and the model does not run the real app. A simulation with the real app is described in [WAN.md](../runtime/WAN.md).

The exact rules of the model are in [PROBLEM.md](../PROBLEM.md).

Words used below:

- **Open node:** a device that others can connect to from the internet. Other devices are closed: a router or mobile operator drops connections that they did not ask for (NAT).
- **Mailbox node:** an open node that keeps messages for somebody. **R** is the number of mailbox nodes per user.
- **On time:** at most 5 seconds later than the best delivery that was possible.
- **Reachable messages:** those that could have arrived on time at all. The model finds them with *flooding*: every device sends everything it knows to every address it knows. All percentages are shares of these messages, so no algorithm is blamed for the impossible.

## Running it

You need JDK 17 or newer, or Docker.

```sh
bash sim/model/run.sh --nodes 300 --hours 48 --seeds 5
```

One network of 300 devices for 48 hours takes about 4 minutes for all algorithms on one processor core. Messages are written only after the first 24 hours (`--warmup-hours`), so `--hours` must be larger than this. With the default of 1 hour there are no messages at all.

| Option | Default | Meaning |
|---|---:|---|
| `--nodes` | 200 | Number of devices |
| `--hours` | 1 | Simulated time |
| `--warmup-hours` | 24 | No messages before this, so that devices get to know each other |
| `--messages-per-day` | 10 | Messages each device writes per day |
| `--seeds`, `--seed` | 1, 1 | How many random networks, and the number of the first one |
| `--algorithms` | see below | Names separated by commas |
| `--home-open`, `--work-open`, `--lte-open` | 0.25, 0.05, 0.02 | Probability that a device in such a network is open |
| `--replicas` | 3 | R, mailbox nodes per user |
| `--republish-minutes` | 60 | How often a mailbox node copies mail to the other mailbox nodes of the recipient |
| `--sybil-share` | 0 | Share of devices that belong to the attacker |
| `--attack-edges` | 0 | Friendships of each attacker's device with honest users |
| `--udp-hole`, `--tcp` | 60, 900 | Seconds until a NAT forgets a UDP or a TCP connection |
| `--loss`, `--late` | 0, 0 | Share of packets that are lost, and that come one step later |
| `--switches-per-hour` | 1 | How often a phone gets a new address on mobile data |
| `--threads` | all cores | The result does not depend on it |
| `--check-ceiling true` | | Also run flooding with real packets and compare (slow) |
| `--csv true` | | One line per algorithm |
| `--packet-types true` | | Count packets by type |
| `--trace NAME --trace-nodes 3,7` | | Show every packet of these devices for one algorithm |
| `--list-losses true` | | With `--trace`: every message that this algorithm lost |

## What it simulates

**Time.** A device changes its state at most once in 5 seconds. A packet needs 0.2 seconds.

**Devices.** 50% Android phones, 25% iPhones, 25% computers. Of every 25 computers, 3 are always on, 14 in the evening and 8 at work. A phone has the app open, in the background, or is offline. An iPhone in the background can receive something only in rare short moments. The day of each device is shifted by up to 1.5 hours.

**The day.** At night a phone is at home on Wi-Fi 85% of the time, during working hours 20%. 40% of phones also have Wi-Fi at work. The rest of the time they use mobile data (LTE). They stay on one Wi-Fi network for 1.5 hours on average. A computer is on for 2 hours at a time.

**Networks.** Whether a device is open depends on its network: 25% of home networks, 5% of work networks and 2% of mobile connections are open. Over a day this makes 9% to 21% of online devices open, the most at night. The others are behind a NAT of one of two kinds. One lets in packets from addresses the device has written to within the last 60 seconds. The other, a symmetric NAT, lets in only packets from open nodes. It is used by 20% of closed home networks and by half of the others. A TCP connection to an open node lives for 15 minutes without traffic. The public address of a home changes every 10 days on average, that of a workplace every 3 days, and on mobile data with every new connection and about once an hour.

**Friends.** Each device has about 6, chosen at random. When two people become friends, their devices exchange addresses and whatever else the algorithm needs. This is the only way in which a device learns about others. No list of open nodes is built in.

**Messages.** 10 per device and day, written while the app is open.

**Battery.** Only the radio in the background is counted. A packet wakes it, and it stays active for a while: on LTE for about 12 seconds, on Wi-Fi for a third of a second. The result is given as a share of a battery of 55 kJ per day.

**The attacker.** One person runs many devices, a *Sybil attack*. They are open, always online, accept messages and drop them. Against Kademlia they also know the addresses of all open nodes, contact each of them every hour, and answer questions only with their own devices.

## The algorithms

Most of them are variants of **Kademlia**, a well-known method for finding things in a network without a centre. Every device has a number, and the mailbox nodes of a user are the open nodes whose numbers are closest to the user's. To find them, a device asks the closest nodes it knows for even closer ones.

| Name | What it does |
|---|---|
| `ceiling` | Flooding. It is 100% by definition and shows how many messages are reachable |
| `direct-only` | Sends to the address a friend had when they met |
| `gossip` | Every 30 seconds sends everything it knows to 3 random addresses |
| `mailbox` | Mailbox nodes by number. Every device tries to know all open nodes |
| `friend-trust` | Mailbox nodes that friends know, chosen once |
| `healing` | The same, but a silent node is replaced and friends are told |
| `kademlia` | Kademlia as described above. Mail is copied every hour. It accepts any node |
| `kademlia-trust` | The same, but it remembers only nodes that friends, and nodes known through friends, have named. A simple form of the published algorithm Whānau |
| `kademlia-trust+` | The same with three improvements: friends tell each other their mailbox nodes; a node that leaves its open network hands its mail over; missing nodes are replaced at once |
| `ablation-records`, `ablation-handoff`, `ablation-refill` | `kademlia-trust` with only one of these three improvements |
| `kademlia-samples` | Like `kademlia-trust+`, but only nodes named directly by friends are remembered. Others are used once |
| `kademlia-local` | Only nodes named directly by friends are used at all, and each mailbox node comes through a different friend. This is closest to how the app chooses |

Without `--algorithms`, all run except `kademlia-local` and the three `ablation-` variants. The timeouts of `mailbox` and `healing` are whole steps of 5 seconds. This may explain a part of their distance to `kademlia`, which waits for 1 second.

## Results

All results are from December 2026, with 300 devices, 48 hours, and messages only on the second day. The files are in `results/`.

### Without an attacker

Five networks, 14,516 reachable messages, R = 3 (`real-300-48h-5seeds.txt`).

| | On time (95% interval) | In the end | Packets per device and hour | Battery per day, Android in background | iPhone |
|---|---|---|---|---|---|
| `direct-only` | 18.9% (18.3–19.6) | 33.8% | 4405 | 64.9% | 2.5% |
| `gossip` | 0.3% (0.2–0.4) | 31.3% | 381 | 25.6% | 0.8% |
| `mailbox` | 63.2% (62.4–64.0) | 81.4% | 108 | 4.4% | 0.9% |
| `friend-trust` | 26.8% (26.1–27.5) | 41.0% | 33 | 2.2% | 0.5% |
| `healing` | 86.1% (85.5–86.6) | 90.3% | 626 | 9.7% | 1.3% |
| `kademlia` | 94.8% (94.4–95.1) | 100.0% | 284 | 3.3% | 1.2% |
| `kademlia-trust` | 96.1% (95.7–96.4) | 100.0% | 277 | 2.6% | 1.1% |

Messages that Kademlia delivers late mostly go to devices that were offline for hours. When they come back, all nodes they know are gone or have moved. A computer that was off all night is the typical case: computers are 25% of the devices and get 53% to 61% of the late messages. Flooding still reaches such a device through a friend whose home address has not changed.

### With an attacker who has no friends

10% of the devices belong to the attacker. 14,479 reachable messages, R = 3 (`real-300-48h-5seeds-sybil10.txt`).

| | On time | In the end |
|---|---|---|
| `kademlia` | 30.6% | 35.1% |
| `kademlia-trust` | 97.2% | 100.0% |

If anyone can offer to keep mail, the attacker gets most of it. If nodes come only through friends, an attacker without friends gets nothing. `mailbox`, `friend-trust` and `healing` stayed about the same as without an attacker. This does not mean that they are safe: in the model the attacker only waited to be found, and nobody finds a device without friends.

### With an attacker who has friends

Again 10% of the devices, and each has g friendships with honest users. Messages on time (`attack-edges-q10.txt`, `local-q10.txt`):

| g | `kademlia` | `kademlia-trust` | `kademlia-trust+` | `kademlia-samples` | `kademlia-local` |
|---|---|---|---|---|---|
| 0 | 30.6% | 97.3% | 98.3% | 97.7% | 98.4% |
| 3 | 29.5% | 24.8% | 29.1% | 42.6% | 70.3% |
| 10 | 28.0% | 24.2% | 27.4% | 40.7% | 54.4% |
| 30 | 27.2% | 22.5% | 27.2% | 38.1% | 44.8% |

Three friendships per device are enough to break algorithms that trust friends of friends. `kademlia-local` holds best, but with 30 friendships it also loses more than half of the messages. This problem is not solved.

### Which improvement helps

Without an attacker, 14,516 reachable messages, R = 3 (`kademlia-variants-300-48h.txt`, `local-q10.txt`):

| | On time | Packets per device and hour | Battery per day, Android |
|---|---|---|---|
| `kademlia-trust` | 96.1% | 277 | 2.6% |
| `ablation-refill` | 96.1% | 291 | 2.8% |
| `ablation-handoff` | 96.6% | 323 | 2.6% |
| `kademlia-samples` | 96.8% | 1161 | 5.6% |
| `ablation-records` | 97.3% | 663 | 4.4% |
| `kademlia-trust+` | 97.5% | 1030 | 4.9% |
| `kademlia-local` | 97.8% | 3275 | 7.5% |

### How many mailbox nodes, and how often to copy

Three networks, 8,722 reachable messages (`replicas.csv`, `replicas-local.csv`, `republish.csv`). The code was newer than for the tables above, so do not compare them.

| | On time | Packets per device and hour | Battery per day, Android | Traffic of an open node, in / out |
|---|---|---|---|---|
| `kademlia-trust`, R = 2, copies every 20 min | 94.5% | 227 | 2.7% | 0.42 / 0.76 kbit/s |
| `kademlia-trust`, R = 3, 20 min | 97.4% | 297 | 2.9% | 0.63 / 1.08 kbit/s |
| `kademlia-trust`, R = 5, 20 min | 99.0% | 442 | 3.1% | 1.10 / 1.89 kbit/s |
| `kademlia-trust`, R = 8, 20 min | 99.7% | 676 | 3.2% | 2.02 / 3.85 kbit/s |
| `kademlia-trust`, R = 5, 60 min | 98.2% | 370 | 3.0% | 0.71 / 1.36 kbit/s |
| `kademlia-trust`, R = 5, 10 min | 99.3% | 543 | 3.1% | 1.60 / 2.56 kbit/s |
| `kademlia-local`, R = 3, 20 min | 99.0% | 2491 | 7.0% | 7.6 / 12.3 kbit/s |
| `kademlia-local`, R = 5, 20 min | 99.3% | 4146 | 8.2% | 13.1 / 24.2 kbit/s |
| `kademlia-local`, R = 8, 20 min | 99.3% | 4324 | 8.4% | 13.8 / 25.7 kbit/s |

More nodes and more frequent copies help, and both cost traffic. The app uses R = 5: see [MAILBOXES.md](../../mobile/direct/MAILBOXES.md#how-many-mailbox-nodes).

`kademlia-local` needs many packets for two things that the app does not do. About 1,400 per device and hour are searches (`FIND`, `FOUND`), and about 900 store the lists of mailbox nodes in the network (`RECORD_*`). In the app, friends send each other these lists directly. So no variant here is exactly the app.

### Other files

`results/sweep-5s-rounds.csv` and `attacks-5s-rounds.csv` come from an earlier version of the model, with steps of 5 seconds and an algorithm (`mailbox+retry`) that no longer exists. `sweep.sh` changes one parameter at a time, and `attacks.sh` changes the attacker's share. Results of today's versions of these two scripts are not stored.

### Two mistakes we corrected

Kademlia waited 10 seconds for a device that did not answer, which made almost everything late. Now it waits 1 second. The variants that trust friends used to forget a node after two failures. In one network of five all devices ended up knowing nobody, and only 0.3% of messages arrived. Now such nodes are kept and tried last.

## Known problems of the model

1. **Friends are random.** In real life friends know each other, some people have very many, and friends are often online at the same time. The variants that trust friends depend on this most.
2. **The network is small.** Of 300 devices, 14 to 43 are open at any moment, so each device knows almost all of them. In a network of a million, searches take more steps and each device knows only a tiny part.
3. **Too few messages to prove 99.9%.** 14,500 messages are enough to distinguish 92% from 95%.
4. **Invented conditions.** The shares of devices, the daily rhythm, and how many networks are open are plausible guesses. Stage 4 of the [plan](../PLAN.md) is to vary them.
5. **The attacker is weak.** It only drops messages. Spam, and an honest friend whose device was taken over, are not simulated.
6. **Flooding is generous.** It remembers every address it ever saw.
7. **The battery numbers are old.** The values for LTE were measured in 2012. An open app and computers are not counted.
8. **The same seed does not always give the same network.** Any change in `Scenario.java` that uses random numbers changes everything after it. Compare only algorithms from the same run.

## How flooding is calculated

Sending all these packets would take time in proportion to N³ per step. `Ceiling.java` calculates the same result directly: it keeps for each device which addresses it knows and which messages it has, and looks only at devices for which something changed. With `--check-ceiling true` both ways run. In two networks of 60 devices for 3 hours they agreed on all 96 messages.

## The code

| File | Content |
|---|---|
| `Params.java` | Every number, and the options above |
| `Scenario.java` | Devices, their day, networks, friends, messages, the attacker, the time limit |
| `Ceiling.java` | Which messages flooding delivers |
| `Network.java` | Which packets arrive |
| `Radio.java` | Battery |
| `Peer.java` | What an algorithm may see and do; flooding and `direct-only` |
| `Gossip.java`, `Mailbox.java`, `Healing.java`, `Kademlia.java` | The other algorithms |
| `Model.java` | Runs everything and prints the result |
