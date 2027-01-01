# What must a network survive?

Start with a working network. Devices can leave together, even while the remaining devices are repairing earlier damage. The question is how long any two survivors can lose contact.

## Starting conditions

Fix a positive group size `m` independent of the eventual network size. Start with any finite number of disjoint groups of `m` friends. Within each group everyone knows everyone else's permanent, unique ID. We also assume that each pair already has an open two-way link. Friendship alone would not imply this transport condition.

There are no other known IDs, links or transfers in flight. There is no directory, global size estimate or ID guessing. A device can call any known ID directly, without knowing whether its owner is online.

Larger networks arise only through introductions and departures. For sequential growth, either input to an introduction can be the result of earlier merges. A new introduction may start at the previous deadline. Preserve actual links, local state, pending obligations and loss histories. There is no free rebuilding phase. Only the founding groups start as complete graphs.

## One round

Rounds give a common unit for delays. Devices can leave permanently; links between survivors do not fail independently. This isolates the damage caused by losing devices.

1. Using only the state at the start of the round, each online device chooses messages to send on existing channels, ordinary links to close and other known IDs to call. It may share only IDs it knows.
2. Departing devices neither send nor receive successfully. Survivors receive messages and decide whether to accept incoming calls, which identify the caller. They cannot see future departures.
3. Two survivors have an ordinary link in the next snapshot exactly when neither closed it and either the old link existed or at least one call was accepted. New information can guide outgoing calls and messages only in the next round.

A path uses ordinary links that exist **at the same snapshot**. Links that existed at different times cannot be combined into a path.

## Which departures count?

Choose a window of `W ≥ 1` rounds and a limit of `k ≥ 0` lost neighbors. For each device, count the neighbors that leave on each transition, using the ordinary links open immediately **before** that transition. The total in every sliding window of `W` transitions must be at most `k`.

Count links across networks too. A simultaneous closure or the observer’s own departure does not cancel a loss. After leaving, the observer incurs no more losses.

For example, if a device loses one neighbor, connects to a replacement and loses that replacement in the same window, it has lost two neighbors. Rewiring never resets the count. The local limit describes how much damage a device must withstand without limiting unrelated departures elsewhere.

The protocol must run for every departure schedule consistent with the introduction below. Check the limit on each run’s actual links. Require success on every run that meets it. Adding links can make a previously allowed schedule exceed the limit, so excluding a failure this way is different from repairing it.

## When is recovery fast enough?

For each choice of `W` and `k`, fix the local rules, readiness condition, introduction duration `T ≥ 1` and recovery allowance `R ≥ 0` before choosing network sizes, IDs, links or events. Otherwise an introduction could require people to wait longer merely because more devices exist elsewhere.

For each pair, start with a snapshot `a` at which it has a path. For **every** `s ≥ a` where both devices stay online through `s + R`, they must have a path at least once in the inclusive interval `[s, s + R]`. With `R = 0` they must always have a path. With `R = 2`, three consecutive disconnected snapshots violate the rule. Different pairs need not recover at the same instant.

- **Within a founding group**, `a = 0`. An introduction does not suspend this guarantee.
- **Between networks**, take two networks with disjoint histories, each grown from one or more founding groups. At any round `c`, one device from each side gets a temporary two-way channel. Both stay online through the deadline `D = c + T`. They can send in rounds `c` through `D − 1`, with last delivery at `D`. The channel reveals no IDs automatically and never counts as an ordinary link. This gives the networks a chance to exchange information without assuming a permanent bridge.
- For every cross-network pair still online at `D`, there must be a suitable `a` in `[c, D]`. Check all recovery windows from that `a`, including those crossing the deadline. The introducers can leave on the next transition subject to the same departure limit. Losing both is allowed for any topology if `k ≥ 2` and there are no other departures.

## What makes a solution practical?

A path across a long chain meets the connectivity rule but can be slow. A complete graph gives short routes but forces each device to maintain a link to every other device. Compare the longest shortest path after stabilization with the busiest device’s memory, active links, incoming and outgoing calls, traffic and computation. Measure preparation, normal operation and repair separately: a cheap average can hide an unmanageable burst.

Growth bounded by a fixed power of the logarithm of network size is a useful target, not a condition for correctness. Each device may store a linear number of contact records. Report how many records remain after departures, including stale entries. Count the cost of learning and refreshing contacts separately from storage. A large address book does not grant free calls or a current list of online devices.

One possible recovery strategy is to keep a small reserve of recently checked contacts alongside the archive. To justify it, show that devices refresh enough of the reserve in less than a fixed time `τ`, that records up to `τ` rounds old suffice to restore actual paths within the recovery deadline even as departures continue, and that the reserve can be renewed through subsequent merges. Freshness must follow from the protocol. The departure limit protects open links only, so every unconnected candidate in a fresh list could still leave at once.
