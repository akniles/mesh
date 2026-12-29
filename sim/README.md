# Simulations and research

Mesh has no servers, so it is not clear in advance how many messages arrive, how late, and what this costs a phone. We cannot ask thousands of people to try every idea, so we simulate devices on one computer. This directory has the simulators, their results, and the plans they serve. It is for people who design or check the way Mesh delivers messages.

**All numbers here come from invented conditions.** We chose how often phones are offline, how many can be reached from the internet, and how networks behave. Use the results to compare ideas under equal conditions. They do not say how well Mesh will work for you.

## Which simulator answers which question

| Simulator | Question | Runs the real app? | Still current? |
|---|---|---|---|
| [model](model/README.md) | Which way of delivering messages without servers is best, and what does it cost in battery and traffic? | No, simplified algorithms | **Yes.** Mailbox nodes in the app are based on it |
| [runtime, `wan`](runtime/WAN.md) | If phones change networks and there are no servers, do friends stay connected? | Yes, but only direct connections | As a comparison: it shows why mailbox nodes are needed |
| `runtime`, local network, [below](#the-app-in-a-simulated-local-network) | How do delivery and traffic change with the number of devices? Do copies on other devices help? | Yes, only direct connections in a local network, with an older way of keeping copies | Results are from December 18–19, 2026, before mailbox nodes |
| `events.cpp`, [below](#random-events-without-the-app) | How often is there a chain of connected devices between two people? | No | Early experiment |
| `mesh.cpp`, [below](#the-first-experiment-couriers) | How much do strangers who carry messages help? | No | Early experiment |

**None of these runs the mailbox nodes of the real app.** The model tests similar algorithms. The app's own code for mailbox nodes was checked only by the runs listed in [RENDEZVOUS.md](../core/RENDEZVOUS.md#what-was-checked) and [SECURITY.md](../mobile/direct/SECURITY.md#what-was-checked).

## What we learned

- **Direct connections alone are not enough.** In the internet simulation, after two minutes only 31 of 92 online devices still had a connected friend.
- **Keeping mail on five other devices works in the model.** About 99% of messages arrive on time, and all arrive in the end. Our target is 99.9%, so this is not enough yet.
- **It matters who chooses these devices.** If one attacker runs 10% of all devices and anyone can offer to keep mail, only about 31% of messages arrive on time. If devices are suggested only by friends, it is 97%. This protection becomes weak when the attacker makes friends with real users.
- **Copies on common contacts were expensive.** In a simulated local network they delivered 1.5% more messages in time and needed more than four times the traffic. This idea was replaced by mailbox nodes.
- **Waiting is often our own fault.** Sending at once when a connection is found, and not at the next tick of a timer, delivered more messages and used less traffic. The app does this now.

## The documents

1. [PROBLEM.md](PROBLEM.md): the task in exact terms: the network, the phones, the attacker, and what counts as success. Start here if you want to propose an algorithm.
2. [model/README.md](model/README.md): the current simulator and its results.
3. [PLAN.md](PLAN.md): the stages of the research and what is done.
4. [runtime/WAN.md](runtime/WAN.md): the internet simulation.

Older reports about the app in a simulated local network:

| Report | What it answers |
|---|---|
| [RESULTS.md](RESULTS.md) | A summary: delivery, traffic and copies at up to 1,000 devices |
| [mesh-route-readiness.md](mesh-route-readiness.md) | Does sending at once help? Yes, and the app does it |
| [mesh-path-and-replication.md](mesh-path-and-replication.md) | Where is time lost: in finding the other device, or in waiting? |
| [mesh-benchmark.md](mesh-benchmark.md) | How to compare two versions of the app fairly |
| [mesh-steady-load.md](mesh-steady-load.md) | How to compare networks of different size fairly |
| [mesh-simulator-scale.md](mesh-simulator-scale.md) | Why the simulator was slow, and what a million devices would take |
| [mesh-acceptance.md](mesh-acceptance.md) | A draft of tests for a very large network. Nobody has run them |

## The app in a simulated local network

`runtime/` starts many copies of the real [core](../core/README.md) in one program, each with its own keys and files. In place of the messenger there is a tiny app, `SimApp`, that only sends lines of text. Only the clock and the network are replaced. The simulator decides which devices can hear each other. The apps have to find each other themselves, by the same broadcasts as in a real local network.

It works in the app's local mode: no internet, no public servers and no mailbox nodes. All these runs were made with version 0.4, but the simulator still works with the code of 0.7.

You need JDK 17 or newer, and `curl` for the libraries. Run from the root of the repository. In all commands `--seed` is the number of a random run: the same number gives the same events.

```sh
bash sim/runtime/run.sh --self-test
bash sim/runtime/run.sh --help
```

| Command | What it simulates | Described in |
|---|---|---|
| `run.sh` | A fixed set of up to 128 devices with changing links | here |
| `run.sh growth` | A network that grows to a given number of devices | here |
| `run.sh steady` | A given number of devices with the same number of messages per device | [mesh-steady-load.md](mesh-steady-load.md) |
| `run.sh benchmark` | A comparison of variants of the app | [mesh-benchmark.md](mesh-benchmark.md) |
| `run.sh scale`, `run.sh load-audit` | Only the parts of the simulator, without the app | [mesh-simulator-scale.md](mesh-simulator-scale.md) |
| `run.sh wan` | The internet | [runtime/WAN.md](runtime/WAN.md) |

### A fixed set of devices

```sh
bash sim/runtime/run.sh --nodes 24 --seed 42 --topology clustered --mean-degree 4 \
  --latency-min-ms 100 --latency-max-ms 300 --loss .2 \
  --p1 .85 --p2 .15 --p3 .80 --p4 .40 --p5 .15 --p6 .12 \
  --messages-csv /tmp/mesh-messages.csv --views-csv /tmp/mesh-views.csv
```

- **Possible links.** `--topology` is `random`, `clustered`, `hubs`, `ring` or `complete`. `--graph-file` reads your own list instead: one `u,v` per line, numbers from 0. The app does not see this list, and no link is active at the start.
- **Contacts.** Each device starts with up to 2 contacts (`--initial-contacts`). Having a contact does not mean having a connection to it.
- **Time.** A run has 100 turns of 500 ms, with four chances for events in each. In every chance each of six events happens with its own probability:

| Option | Default | Event |
|---|---:|---|
| `--p1` | .65 | A link between two online devices appears |
| `--p2` | .22 | A device goes offline and loses all links |
| `--p3` | .80 | A device writes to one of its contacts, even if it is offline itself |
| `--p4` | .28 | A device comes online with a new address and without links |
| `--p5` | .22 | An active link disappears |
| `--p6` | .12 | A device gets another person's contact link |

Packets take 20–80 ms, and 20% are lost (`--loss`). The report counts messages saved by the recipient and confirmed to the sender within 20 seconds (`--deadline-ms`) and by the end. `--messages-csv` writes every message, with −1 for what did not happen. `--views-csv` compares the real links with what each app believes.

`runtime/graph-results.csv` has nine runs with 24 devices: three kinds of network, each with fast packets, slow packets (300–600 ms), and frequent changes. For example, in the random network 192, 79 and 47 of about 600 messages were saved within 20 seconds. `runtime/results.csv` has three older runs.

### A growing network

```sh
bash sim/runtime/run.sh growth --self-test
bash sim/runtime/run.sh growth --target 1000 --arrival-rate 60 --toggle .04 \
  --messages-csv /tmp/mesh-growth-messages.csv
```

It starts empty. New devices join at random moments, on average `--arrival-rate` per second, and add two existing users as contacts (`--parents`). Every 500 ms each device may go online or offline (`--toggle`), links appear and disappear (`--link-up`, `--link-down`), and devices write messages (`--send`). When the target number is reached, no more devices join, and the simulator watches for another 60 seconds.

**What is counted.** The simulator notes when the two devices of a message first have a working direct link that is long enough for one packet. The main number is how many messages arrive within 30 seconds from that moment. Messages that never had such a link are counted separately. So are messages whose link came less than 30 seconds before the end, because they did not get the full time.

`--link-model known` keeps a link between two contacts whenever both are online. The default, `flapping`, lets links come and go. To compare the two on the same messages:

```sh
bash sim/runtime/run.sh growth --send .50 --deadline-ms 5000 --observe-ms 0 --link-model flapping \
  --messages-csv /tmp/mesh-original-cohort.csv
for model in flapping known; do
  bash sim/runtime/run.sh growth --send .50 --deadline-ms 30000 --observe-ms 60000 \
    --link-model "$model" --replay-csv /tmp/mesh-original-cohort.csv \
    --messages-csv "/tmp/mesh-${model}-30s.csv"
done
```

With links that come and go, 5,520 of 7,432 messages arrived within 30 seconds of the first link. With lasting links, 6,780 of the same 7,432 did. The data are in `runtime/growth-30s-results.csv`. Older runs with a limit of 5 seconds are in `runtime/growth-results.csv` and `runtime/growth-contact-results.csv`.

### Copies on common contacts

This is an older idea than mailbox nodes. Alice allows a contact to keep mail for her. The permission is signed and valid for 7 days. Bob, who has no connection to Alice, can then leave an encrypted message with this contact, who passes it to Alice when they meet. A contact keeps a message for at most a day, 64 messages in total and 12 per recipient. The code is `PeerRelay.java`. Only the field test build of the app turns it on.

```sh
bash sim/runtime/run.sh --relay-self-test
bash sim/runtime/run.sh growth --send .50 --deadline-ms 5000 --observe-ms 0 \
  --link-model flapping --messages-csv /tmp/mesh-original-cohort.csv
for policy in off eager paced compact packed; do
  bash sim/runtime/run.sh growth --send .50 --relay "$policy" --relay-underlay 2 \
    --background false --replay-csv /tmp/mesh-original-cohort.csv
done
```

`off` means no copies, and `eager` two copies. `packed` is the same as `eager` with smaller packets. `paced` and `compact` send less often. The results are in [RESULTS.md](RESULTS.md#copies-on-common-contacts).

## Random events without the app

`events.cpp` is a small C++ program. In each step at most one thing happens: a link appears, a device goes offline or comes back, a link disappears, or somebody writes a message. A message arrives only over a direct link, now or later. The program also counts how often a chain of links would have connected the two people at the moment of writing.

```sh
c++ -std=c++17 -O2 sim/events.cpp -o /tmp/mesh-events
/tmp/mesh-events --self-test
/tmp/mesh-events --nodes 1000 --ticks 100000 --seed 42 --ttl 1000 --trace /tmp/mesh-trace.csv
```

| Option | Default | Event |
|---|---:|---|
| `--p1` | .36 | A link appears between an online device and one of its neighbours, or with probability `--random-contact` (.15) any other device |
| `--p2` | .10 | An online device goes offline |
| `--p3` | .27 | An online device writes to one of its contacts |
| `--p4` | .12 | An offline device comes back |
| `--p5` | .10 | A link disappears |

At the start a device is online with probability `--initial-online` (.70) and has 8 contacts, its neighbours on a ring (`--known-degree`). A message expires after `--ttl` steps. The trace has a line for each step, and `-1` for messages that did not arrive.

To answer "are these two connected?" for every message quickly, the program first records the whole run. It then sorts links by the time they existed (a segment tree) and joins groups of devices with a structure that can undo joins (union-find with rollback). This takes O(T + (L log T + Q) log N) time for N devices, T steps, L links and Q messages. It works only for a run that is already recorded. Radio interference is not simulated.

No results of this program are stored here.

## The first experiment: couriers

`mesh.cpp` asks whether a message reaches more people if strangers can carry it: a stranger takes a copy when they meet the sender and hands it over when they meet the recipient. It needs GCC on Linux.

```sh
bash sim/run.sh > results.csv
```

Each phone is opened 4, 8, 16 or 32 times a day at random moments, for two minutes. The sender writes once to one of 20 friends. Two phones that are online together can connect with a probability of 70%, which stays the same for the pair. At most three couriers take a copy, and each hands it straight to the recipient. There are no limits on traffic or storage.

Of 20,000 messages in a population of a million phones, this many arrived within a day (`sim/results.csv`, the first of three runs; the others are close):

| How | Arrived within a day |
|---|---:|
| Only directly | 5,660 (28%) |
| 8 possible couriers | 8,841 (44%) |
| 32 possible couriers | 12,212 (61%) |
| The 8 most active of 32 | 11,630 (58%) |

So couriers help a lot, and a few active ones are almost as good as many random ones. Mailbox nodes use the same idea, but the sender does not have to meet a courier by chance: open devices can be reached whenever they are online.

In the file, `minute`, `hour` and `day` count messages that arrived within that time. `apart` counts pairs that were never online together, `rescued` those of them whose message still arrived. `deposits` counts copies, `no_deposit` messages without a copy. `p50`, `p95` and `p99` are minutes until arrival, only for messages that arrived.
