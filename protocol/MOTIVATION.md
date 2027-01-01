# Why Mesh requires bounded recovery

Mesh aims to keep a peer-to-peer network usable when devices go offline, without relying on a permanent server to reconnect the survivors. Two independently running networks should be able to join through one temporary contact. Once they join, losing that contact must not permanently split them again.

The practical constraint is that ordinary devices do the work. A solution that makes every device maintain a connection to every other device solves the connectivity problem but costs more with every new participant.

## From asynchronous delivery to a graph problem

When the sender and recipient are never online together, a third device must retain a copy. By the time the recipient is online, the sender may have left and the copy may have moved. The device holding it and the recipient may have no social connection.

Suppose the two devices that introduced their networks go offline. There may now be **no friendship across the split**, yet the only surviving copy can be on one side and its recipient on the other. Keeping every online pair of friends connected would allow this failure.

Mesh therefore asks for reachability between **every pair of surviving devices** in the joined network. This is a design choice: a system with fixed, known storage assignments could ask for fewer paths. Covering every pair lets applications change where they store data without telling the network which pairs matter.

In the [network model](MODEL.md), a vertex is an online device and an edge is an open, two-way link. A path can use intermediaries, so the endpoints need not maintain a direct connection. All links on the path must exist at the same instant. An address book alone cannot carry data, and counting links from different times would assume that intermediaries can store and forward messages.

This separates two questions. The network must restore opportunities to communicate. The application must keep a copy alive, locate it and transfer it. A momentary path does not prove delivery, and the current model does not cover a recipient rejoining.

## Why these guarantees?

| Requirement | Reason |
| --- | --- |
| Keep each original network usable from the start, including during a merge. | A new introduction should not interrupt existing users indefinitely. Checking only the final network would miss outages affecting devices that leave before the merge ends. |
| Give every cross-network pair still online at the deadline a path by then. | A single link between the introducers says nothing about whether the rest of either network can reach it. Pairs that no longer exist cannot communicate. |
| Keep the obligation after both introducers leave. | Otherwise they become permanent infrastructure. A stored copy can outlive both of them. |
| Allow a bounded interruption for each pair. | A relay can leave before its replacement connects. Continuous connectivity would rule out useful repair strategies; eventual connectivity alone would allow an arbitrarily long outage. Different pairs can recover at different times. |
| Check every recovery window, starting at the pair’s qualifying connection, even across the merge deadline. | Restarting the timer on each departure or at the deadline could hide a long outage. With a two-round allowance, three consecutive disconnected snapshots violate the guarantee even if a different device leaves each round. |
| Choose the merge and recovery limits before knowing the network size or layout. | Two people making an introduction should not have to stay online longer because a remote network grew. An outage should have a predictable upper bound. This is a target in rounds, not a promise in seconds. |
| Require success on every allowed execution. | A rare permanent split can strand the only copy. An average success rate answers a different question. Requiring an execution for each input also prevents a protocol from avoiding a difficult case by refusing to run. |

## Why restrict the environment?

These assumptions define which failures the guarantee covers. They are not claims about how the public Internet behaves.

### Starting state and discovery

| Assumption | Reason |
| --- | --- |
| Start with any finite, nonempty connected graph, including a chain or a single device. | Completely isolated groups with no shared contacts cannot discover each other without outside help. Requiring a well-connected starting layout would give the protocol part of the solution. |
| Give each device a unique, stable ID and only its own and its neighbors’ IDs initially. No directory, guessed IDs, network size or pending transfers. | Stable names let peers reuse learned contacts. The other restrictions make the protocol account for where information comes from rather than assuming a membership service or a hidden bootstrap message. |
| Allow a quiet preparation period using the same communication rules. Its length may depend on size. | Information can travel only one existing link per round. On a long chain, a middle device could otherwise leave before either side learned how to contact the other. |
| Reach readiness in finite time and stay ready. Start from any reachable ready state with the original graph, accurate neighbor records, finite local memory and no unfinished transfers. | This rules out a free directory, extra links or a lucky start time. Readiness describes what preparation achieved; devices need not know when the entire network is ready. |

### Communication and departures

| Assumption | Reason |
| --- | --- |
| Any device can call a known ID. Devices have the same capabilities. | This isolates discovery and repair from address resolution, NAT and relay selection. A known ID still gives no evidence that its owner is online. |
| Use synchronous rounds. Choose sends, calls and closures from local state before departures. Use new information only in the next round. | This gives deadlines a unit and prevents instant forwarding through an arbitrary number of devices or choosing replacements with advance knowledge of failures. |
| Only survivors exchange messages. A receiver sees the caller’s ID and can reject a call. Either endpoint can close a link. | A departing device cannot be relied on for a final handoff. Admission and closure let devices control their own connections. A rejected call still costs work. |
| Devices leave permanently. Links between survivors do not fail independently. | This isolates loss of peers. Returning devices introduce stale state; independent link failures could partition a network without a single departure. Both need separate rules. |
| Limit each device to `k` neighbors lost in any `W` consecutive transitions. Allow simultaneous departures and no pause for repair. | A global limit could allow every neighbor of one device to vanish while most of the network is unaffected. A local limit bounds concentrated damage while permitting unrelated failures elsewhere. |
| Count ordinary links immediately before each departure, including cross-network links. Count losses even if the observer also leaves or closes the link. | These are the connections exposed to that failure. A replacement lost later in the same window counts again. Neither rewiring nor the order of simultaneous events should erase a loss. |

The last rule affects comparisons. If a device loses two peers but was connected to only one, it loses one neighbor. A protocol that connected it to both loses two. With `k = 1`, the second run is outside the guarantee. **Excluding a failure is different from repairing it.** The [experiments](lab/README.md) report these outcomes separately.

### Joining two networks

The networks prepare independently and share no IDs or links. One temporary two-way channel opens at an arbitrary round. This tests whether one encounter suffices without a common directory or a second introduction. The channel can carry messages but reveals no IDs automatically and never counts as a path. Otherwise the introduction itself could pass the test.

Both introducers stay through the deadline so that the protocol has a chance to exchange information. If either could disappear before the first delivery, the two sides could remain indistinguishable from networks that never met. Protection for the entire interval is a simplifying assumption, not a proven minimum. After the deadline the usual departure limit applies.

## Why aim for polylogarithmic cost?

Three layouts show why connectivity alone is too weak a measure of practicality:

| Layout with `n` devices | Most links at one device | Longest shortest path | Cost |
| --- | ---: | ---: | --- |
| Every pair connected | `n − 1` | 1 hop | Every device pays for every new participant. |
| Star | `n − 1` | 2 hops | The average is below two links, but the center carries the network. |
| Chain | 2 | `n − 1` hops | Even without failures, a message may need a relay at nearly every device. |

For `n ≥ 3`, these examples motivate two separate targets: low cost at the **busiest device** and short paths **after the network stabilizes**. A short recovery time only says when a path exists. It says nothing about how many hops the path takes.

Polylogarithmic means bounded by a fixed power of `log n`, up to a constant factor. For example, growing from 1,024 to 1,048,576 devices multiplies a linear cost by 1,024, while `(log₂ n)²` grows from 100 to 400. This leaves room for extra neighbors and shortcuts without asking each device to keep up with the full population. The exponent and constants still matter. This is a comparison target, not a consequence of asynchronous delivery or a proven optimum.

Measure the resources separately:

- **Open links and call attempts.** Accepting ten calls can still require processing thousands of incoming requests. Count outgoing attempts and failed retries too.
- **Memory and update traffic.** A linear archive of IDs may be affordable if it rarely changes. Refreshing the entire archive every round or repeatedly calling stale entries may not be.
- **Bytes and computation.** A single message can carry a full membership list. Counting messages hides both bandwidth and the work of processing that list.
- **Initial, steady and peak costs.** Report inherited links separately: the input can already be a star. Measure preparation, merging and repair as well as quiet operation, since a burst can exhaust a device exactly when recovery matters.

[The two-round Flood solution](README.md#how-the-two-round-solution-works) shows that the timing guarantees are compatible when resources are unlimited. The open question is which costs can be reduced together while preserving those guarantees.
