# Plan: from the problem statement to a working protocol

The protocol has to be good at three things at once: delivery (UX), security
and cost (traffic and battery). Improving one usually hurts another. So every
algorithm gets one scorecard with all three, and we compare algorithms by
which ones are not worse on every line.

The problem statement is in [PROBLEM.md](PROBLEM.md).

## 0. Scorecard with fixed targets

Defined in [PROBLEM.md, "Scorecard"](PROBLEM.md#scorecard). Done when the
targets are written down and every metric has an exact definition.

## 1. Problem statement, version 2

Add to the model what changes the answer:

- device states: offline, foreground, background, with different rules for
  iOS, Android and desktops;
- TCP to open nodes, whose NAT mapping lives much longer than UDP;
- IPv6;
- a node knows its own class and may act on it;
- the adversary;
- the radio energy model.

Done when PROBLEM.md describes all of it and the success criteria are the
scorecard targets, not asymptotics.

## 2. Model simulator

A new simulator for the model in PROBLEM.md. It runs in rounds, millions of
runs are fine. It is separate from `runtime/MeshWan.java`, which runs the real
client.

- Scenario generator: classes, sessions, device states, friends, messages,
  adversary nodes.
- Flooding oracle: which messages are reachable.
- Energy model: radio wakeups, seconds in high-power state, joules.
- Output: the scorecard, and for every lost message the reason it was lost.

Done when flooding scores 100% on its own scenarios, and small cases checked
by hand match.

## 3. Baselines without attacks

All on the same scenarios:

1. the current client (lower bound);
2. flooding (ceiling);
3. epidemic routing with a bounded cost (spray-and-wait is the same idea with
   a copy limit and was not built separately);
4. Kademlia over open nodes, mailboxes at the k open nodes closest to
   hash(B), a relay for closed nodes;
5. the same, but open nodes are chosen through the friend graph. Moved to
   stage 5: without an adversary it can only do worse than 4, its point is
   security.

If baseline 4 meets every target without attacks, the hard part is battery
and security, and the following stages focus on them.

Done so far (December 2026), on 300 nodes with a daily rhythm: Kademlia 94.8%
on time, the trusted variant 96.1%, at 3.3% and 2.6% of battery a day; at 10%
Sybil nodes plain Kademlia falls to 30.6%, the trusted one holds at 97.2%.
Neither meets the targets. Details in [model/README.md](model/README.md#results).

## 4. Parameter sweep

We do not measure parameters in the field. Instead we simulate every
algorithm over the ranges from published measurements:

| Parameter | Range |
|---|---|
| Share of open nodes p_O | 0.01% to 5% |
| Share of symmetric NAT | 10% to 60% |
| Share of IPv6 | 0% to 60% |
| UDP hole lifetime | 10 s to 200 s |
| TCP mapping lifetime | 2 min to 2 h |
| Time in foreground | from session data |
| Network switches | 0 to 20 per day |
| N | 10³ and up |

Output: a map of where each algorithm meets the targets and where it fails,
with a saved counterexample for every failing region.

## 5. Attacks

The adversary gets open nodes most cheaply: a rented server is an open node.
And open nodes are what everything relies on. So the Sybil attack on open
nodes is the main one.

| Attack | What it does | Measured |
|---|---|---|
| Sybil | A share q of open nodes belongs to the adversary | score as a function of q |
| Blackhole | Accepts messages and drops them | score(q) |
| Eclipse | Surrounds hash(B) with its nodes | delivery to the chosen B |
| False address | Announces a wrong address for someone else | share of wrong addresses used |
| Replay | Repeats old packets | duplicates accepted |
| Spam, DoS | Fills a mailbox or an open node's bandwidth | victim's disk and traffic, score |
| Observer | Records who talks to whom | metadata leaked |

Defenses to test:

- choose open nodes through friends, then friends of friends, before random
  DHT nodes;
- mailbox copies on independent nodes;
- delivery acknowledgements, and a retry by another path;
- address records signed by the owner, with a version number;
- a token per friendship, without which a mailbox does not accept a message;
- rate limits.

In worst-case search, the adversary also chooses where its nodes are, not
only which nodes go offline.

Done so far (December 2026): blackhole Sybil nodes that are open, always
online and have no friends. Mailboxes by hash fall to 80% on time at q = 10%;
mailboxes on open nodes chosen through friends stay at 99%. Left for later,
since they do not change the architecture: an adversary that befriends honest
users, a compromised friend, and the other attacks in the table.

## 6. Checking the simplifications

For every row in the table of simplifications, run the best algorithm with
and without it: packet loss, varying latency, reused addresses, open nodes
changing address, daily rhythm. If the scorecard moves noticeably, the
simplification is removed from the model.

## 7. Our own algorithm

Look at what the best algorithm fails on, change it, rerun stages 3 to 6.
Ideas to start with:

- open nodes chosen through the friend graph;
- keepalive over TCP to one open node instead of UDP to every friend;
- keepalive interval that depends on class and device state;
- on iOS, only check the mailbox on each wakeup.

The result is either an algorithm that meets every target, or a proven
trade-off and an explicit decision which target to relax.

## 8. Formal part

In Lean: the model, the flooding ceiling theorem, the fresh-address lemma.
For the final algorithm: its security under an adversary share q and its cost
bound.

## 9. Moving to reality

1. Put the algorithm into the real client, run `runtime/MeshWan.java`
   with loss, latency and NAT, and compare the scorecard with the model.
2. Calibrate the energy model once on 2–3 phones (Android Battery Historian,
   iOS Energy Log): does the computed energy match the measured one.
3. A pilot on dozens of real devices. A gap between pilot and model points to
   a broken assumption, and we go back to stage 1.

## Order

0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 → 9.

Attacks come after the baselines: first make sure things work without an
adversary.
