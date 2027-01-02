# Can a few links replace a full address book?

Place devices in ID order. If a device leaves, its neighbors can try to reconnect by calling devices a few positions farther along the line. The first experiment shows why a rule that survives one wave of departures needs a second test.

Run from the repository root with Python 3 and assertions enabled:

```sh
python3 protocol/lab/first_wave.py
python3 protocol/lab/repeated.py
python3 protocol/lab/merge.py
python3 protocol/lab/spread.py
python3 protocol/lab/circle.py
python3 protocol/lab/epoch.py
```

- **One wave.** On a prepared path, calling the devices two and three positions to the right passes all 2,753 validation cases. Calling only the second misses 1,653. A failure means a surviving pair has no path immediately after the transition.
- **Circular repair.** Start just after admission without inherited links. With 16 devices, no departures and a loss limit of one, retaining six neighbors per direction but calling every unlinked short-arc proposal repeatedly rebuilds discarded links. In six rounds this creates 88 links counting reopenings. Skipping proposals behind six linked neighbors reduces this to 40. The peak stays at three attempts per device: the first batch arrives when only five neighbors are linked in each direction.
- **Repeated waves.** Compare fixed contacts, larger caches, full lists and refreshed neighborhoods. In the output, a number is the first disconnected round, `None` means no observed disconnection and `inadmissible` means the departures exceeded the [local limit](../MODEL.md) on that run’s links. Only compare repairs on schedules allowed for both methods.
- **Two networks.** Check which links survive an introduction and subsequent departures. The script counts attempted calls, the largest incoming batch and the largest number of open links. Rejecting calls can reduce open links without reducing how many calls arrive.

In the startup comparison, each path has 16 devices. The right endpoints introduce the networks. All 14 interior devices on each path leave in the first round, then both introducers leave in round five. Each device loses at most two neighbors in any two rounds. Sampling the last 15 IDs before the first departure misses the left endpoint on each side. All three crossing links then depend on the introducers. Sampling after the first round instead gives the two left endpoints a direct link before the introducers leave. Both variants send once in round two; the difference is when they choose the IDs.

## Can fewer devices repeat the merge notice?

`epoch.py` tests a variant of the five-round cycle. The introducer marks positions `10k+1` through `14k+1` in each stored direction, counting from one before departures. It flags those recipients in the first broadcast. Everyone keeps direct copies, but only marked recipients repeat. The test counts incoming copies before delivery losses and compares every decision with the frozen combined order.

For any reader beyond direct coverage but within the horizon, every marked position in that direction is within direct coverage of both ends. At most `4k` of the `4k+1` positions can disappear in four rounds at the protected introducer. [Lean](../lean/MeshProtocol/Splice.lean) proves this common surviving relay from installed rows and link retention. `Partition.selectivePlans` derives both ordered plans on both sides from neighbor replies and finite queues of notices. If this is the only introduction touching either input cycle in the batch, concurrent introductions elsewhere cannot change even the order of the copies received. Initial link separation keeps the opposite notice out, even at readers beyond the horizon. `Partition.selectiveDecisions` derives isolation from prior network membership and independent introductions. For one renewal with installed reserves, retained links until cutover and the sliding loss bound, both ordered plans agree with unrestricted repeats at every device online before cutover. This includes untouched networks and callers about to leave. [Lean](../lean/MeshProtocol/EpochRun.lean) also compares the two executions from founding cliques with matching local ID orders. `Selective.sameRun` proves equality of the installed lists at every switch and ordinary links at every snapshot if **either** execution meets the sliding loss limit. Thus `Selective.budget_iff` rules out a misleading saving: selective repeats do not exclude any previously allowed departure schedule. The packets in flight need not agree.

With `k = 2` and horizon 51, the incoming repeat bound drops from 102 to 18 packets per device before deduplication (10,506 to 1,854 ID entries including the pivot, excluding headers). A selected sender can still send 102 packets. Selection needs no new links.

[The queue bound](../lean/MeshProtocol/Splice.lean) (`Partition.repeatPeak`) counts distinct sender–packet pairs across one input cycle, even with other independent merges in progress. At most one introducer on the cycle seeds the queues. Its two marking ranges can overlap, but each relay queues the same packet only once. `Partition.attemptPeak` checks that the reader’s two lists, combined without duplicates and restricted to devices still present at the start of the repeat round, enumerate exactly its open channels. Counting each queued packet once per channel gives at most `2(4k+1)` attempts toward that reader, even if the reader or a sender leaves during the round. This counts identical packets from different neighbors separately. Starting from the founding groups, [Selective.repeatTraffic](../lean/MeshProtocol/EpochRun.lean) applies this bound at every renewal on the selective execution’s own loss budget. Each copy carries one local ID and two prefixes of at most `H` IDs each. Even when the prefixes overlap, both occurrences cost space, giving at most `2(4k+1)(2H+1)` incoming ID entries in the repeat round.

**Can one relay hit both peaks?** No. A relay occupies one of the marked positions and has no channel to itself. Lean counts its own queue alongside its neighbors' queues. Each device has at most one packet to repeat over at most `2H` channels. A device sending that packet can receive at most `2(4k+1)−1` copies. Thus `Selective.repeatTraffic` bounds outgoing ID entries by `2H(2H+1)` and the sum of incoming and outgoing entries by `(2H+8k+1)(2H+1)` in that round.

With `k = 2`, a nine-round window and 64 founding groups of six, `epoch.py` merges equal-sized networks in pairs at successive deadlines. Without departures one relay sends 10,506 entries and receives 1,751 in the same round, reaching the combined bound of 12,257. Another device receives 1,854 and sends none. When both introducers leave immediately after each deadline, the observed combined peak is 12,051. These counts include attempts lost to departures, not headers or other rounds.

## Can a relay send fewer copies?

In the sliced variant the introducer replaces the repeat flag with a direction and a one-based position `j` in its frozen row. If both directions mark the same relay, suppress that repeat: the two positions sum to the cycle length, at most `28k+2`, so everyone is within direct range `h = H−10k` in at least one direction. Otherwise the relay skips `h−j` entries of its own frozen row in the marked direction and takes the next `10k`. Only then does it discard missing links. Filtering first could shift the first needed reader out of the slice.

A reader at distance `h < d ≤ H` occurs at position `d−j` from the relay. This fits even the shortest guaranteed row because `j ≥ 10k+1`. [Lean](../lean/MeshProtocol/Splice.lean) checks this inclusion, the slice length and the arithmetic for double marks. For one direction, `slicedDelivery` finds a direct link or a surviving relay with the correct instruction and destination. `Partition.sliced_exact` checks both directions of the mailbox specification: with installed rows, protected sources and no rewiring during the broadcasts, a packet is present exactly through local retention, direct receipt or an instructed repeat over surviving channels. The repeated-merge execution proof still uses unrestricted destinations for marked repeats.

In the same 64-group tests the peak outgoing repeat volume was 2,060 ID entries both with and without departures. The peak sum of incoming and outgoing entries was 2,987 with retirement and 2,060 without it. These figures exclude the direction and offset header on the preceding broadcast, which still goes to all linked neighbors. The simulator checks every ordered plan against the frozen splice before installation.

## Can forwarding overload a single device?

Start with one device linked to the lowest ID in a stable ordered network. Every three rounds it sends its ID across all its crossing links, the recipients forward it within 11 positions including themselves, and everyone reached calls it once. Accept all calls and keep all links. With 96 peers, at most 11 new links arrive per batch, yet eventually all 96 call at once. Forwarding only to the six lowest IDs in each local packet instead keeps the peak at six. Neither run has departures.

The [spread proof](../lean/MeshProtocol/Spread.lean) checks the general static recurrence, not its realization from preparation or the effect of departures. The [neighbor selection proof](../lean/MeshProtocol/Neighbors.lean) checks a local property of an ordered network. Neither establishes that an arbitrary network can reach that layout, merge and maintain short routes at low cost.
