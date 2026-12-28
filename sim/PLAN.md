# Research plan: from the problem to an algorithm in the app

This is the plan for finding a way to deliver messages without servers. For each stage it says what has to be done and what is done. It is for people who continue this research.

An algorithm must be good at three things at once: delivery, security, and cost in traffic and battery. Improving one usually makes another worse. So every algorithm gets the same table of measurements, the [scorecard](PROBLEM.md#scorecard), and we compare whole tables.

**State in December 2026.** The problem and the simulator are ready, the first algorithms are compared, and one attack is studied. No algorithm reaches the targets. We did not wait for the end of the plan: the app already has [mailbox nodes](../mobile/direct/MAILBOXES.md) based on the results so far.

| Stage | State |
|---|---|
| 1. Describe the problem | Done: [PROBLEM.md](PROBLEM.md) |
| 2. Write the simulator | Done: [model](model/README.md) |
| 3. Compare algorithms without an attacker | Done, targets not reached |
| 4. Vary the conditions | Started: scripts exist, results for today's version are missing |
| 5. Attacks | Two of the attacks are done |
| 6. Check the simplifications | Not started |
| 7. Our own algorithm | Started: variants of Kademlia |
| 8. Proofs | Not started |
| 9. Real devices | Started: the app has mailbox nodes, the [field test](../field-test/README.md) is prepared |

## 1. Describe the problem

Done when PROBLEM.md has device states (open, in the background, offline) with different rules for iPhone, Android and computers; TCP connections to open nodes; IPv6; the attacker; the battery; and targets in numbers.

The simulator does not have IPv6 yet.

## 2. Write the simulator

It must create random networks, find out which messages could be delivered at all, count battery use, and explain why a message was lost. It does not run the real app. That is what [`runtime`](runtime/WAN.md) is for.

Done when sending everything to everybody (flooding) delivers 100% of the messages that are possible, and small cases agree with a calculation by hand.

## 3. Compare algorithms without an attacker

On the same networks:

1. only direct connections, as the app did at that time;
2. flooding, the upper limit;
3. passing messages on to a few random devices (`gossip`);
4. Kademlia with mailbox nodes;
5. the same, but nodes are suggested only by friends.

With 300 devices Kademlia delivers 94.8% of messages on time and uses 3.3% of the battery per day. With nodes suggested by friends it is 96.1% and 2.6%. The targets are 99.9% and 2%. With more mailbox nodes and more frequent copies, 99.0% to 99.7% arrive on time.

## 4. Vary the conditions

We do not know the real conditions. So every algorithm should be simulated over the ranges found in published measurements:

| Condition | Range |
|---|---|
| Share of open nodes | 0.01% to 5% |
| Share of symmetric NAT | 10% to 60% |
| Share of devices with IPv6 | 0% to 60% |
| Time until a NAT forgets a UDP address | 10 s to 200 s |
| Time until a NAT forgets a TCP connection | 2 min to 2 h |
| Time with the app open | from published data |
| Changes of network | 0 to 20 per day |
| Number of devices | 1,000 and more |

The main results of the model use 9–21% of online devices as open nodes, far above this range. So this stage matters: with fewer open nodes the results may be worse.

The result should be a map that shows where each algorithm reaches the targets, with an example for every region where it fails. The script `model/sweep.sh` varies five conditions, one at a time.

## 5. Attacks

Everything depends on open nodes, and a rented server is an open node. So it is cheap for an attacker to offer many of them. This is the most important attack.

| Attack | What the attacker does | What we measure |
|---|---|---|
| Sybil | Runs a share q of all open nodes | The scorecard for different q |
| Blackhole | Accepts messages and drops them | The same |
| Eclipse | Surrounds one victim with their own nodes | Delivery to this victim |
| False address | Announces a wrong address for somebody | How often it is used |
| Replay | Sends old packets again | How many are accepted twice |
| Spam | Fills mailbox nodes or the connection of an open node | Space and traffic of the victim, and the scorecard |
| Observer | Writes down who writes to whom | What becomes known |

Ideas for protection: nodes suggested by friends before random ones; copies on nodes that do not depend on each other; confirmations and a second attempt by another way; signed lists of addresses with a version number; a permission for each friendship, without which a mailbox node takes no message; limits on the rate.

**Done:** Sybil and blackhole together, with and without friendships between the attacker and honest users. If anyone can offer to keep mail, 10% hostile devices reduce delivery on time to about 31%. If friends suggest the nodes, it stays at 97%, but only while the attacker has no friends ([results](model/README.md#with-an-attacker-who-has-friends)). The other attacks are not simulated, and neither is an honest friend whose device was taken over.

## 6. Check the simplifications

PROBLEM.md has a table of simplifications. For each row, run the best algorithm with and without it: lost packets, changing delays, addresses used again by others, open nodes that move. If the result changes clearly, the simplification has to go.

## 7. Our own algorithm

Look at what the best algorithm fails on, change it, and repeat stages 3 to 6. The first ideas: nodes suggested by friends; one TCP connection to an open node instead of packets to every friend; a different rhythm for each kind of device; on iPhone, only asking for mail in the short moments when the system wakes the app.

The result is either an algorithm that reaches all targets, or a proof that this is impossible, and then a decision which target to lower.

## 8. Proofs

Write the model in the proof language Lean and prove two statements from PROBLEM.md: no algorithm can deliver more than flooding, and a node with a new address reaches only open nodes. For the final algorithm, prove what it guarantees against a share q of hostile nodes and what it costs at most.

## 9. Real devices

1. Put the algorithm into the app and run the app in the simulated internet, `runtime/MeshWan.java`, with losses, delays and NAT. The first half is done. The second is not: this simulation runs the app without mailbox nodes.
2. Compare the calculated battery use with two or three real phones.
3. Test with dozens of people. If the result differs from the model, find the wrong assumption and go back to stage 1.
