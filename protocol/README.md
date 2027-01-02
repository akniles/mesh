# Mesh Protocol

Can two independent networks join through a single temporary connection and stay connected after both ends of that connection go offline?

**Yes.** Flood uses unrestricted resources. A [cyclic construction](#can-the-cycle-survive-departures-during-repeated-merges) gives a paper argument for bounded local costs under repeated merges, but paths can be long. The open question is how to keep routes short as well.

The reason to keep the networks together is [asynchronous delivery](MOTIVATION.md). A device holding a message for someone else may be the only one with a copy.

## What counts as staying connected?

Two devices are connected if there is a path of open links between them. They need not talk directly. Knowing an address does not count as an open link.

- **Before an introduction**, each network must keep its own devices connected.
- **During an introduction**, every pair across the two networks that stays online through the deadline must get a path by that deadline. The temporary connection itself doesn't count.
- **Afterwards**, the same recovery guarantee applies across the combined network, even if both devices that made the introduction leave. Each pair can lose its path briefly, but another departure cannot restart the recovery clock.

Both time limits must be independent of network size. The [network model](MODEL.md) specifies how rounds, departures and deadlines work.

## How the two-round solution works

The proof below covers one merge given complete ID lists on each side. A fixed group of mutual friends with direct links already has that information. For repeated merges, the protocol must establish what the next merge needs from the state it actually reached.

The simplest solution is called **Flood**. Before departures begin, devices pass the IDs they know to their neighbors. Eventually each device knows every ID in its own network. This preparation can take longer in a larger network.

Once prepared, every device calls every other ID it knows in each round and accepts incoming calls. It also sends its list of IDs over existing links.

1. **First round of the introduction.** The two devices making the introduction exchange their networks’ lists. Within each network, every surviving pair now has a direct link.
2. **Second round.** Each introducer calls the devices on the other side and shares the new list with its own side. By the end of the round every surviving pair has a path, and every survivor knows the IDs from both sides.

If the introducers leave in the next round, the other devices can already call one another. There is no gap in connectivity. The proof needs the introducers to stay through the second round, but does not otherwise limit how many devices can leave.

## What changes if the initial graph is arbitrary?

The chain below is a comparison case, not an allowed founding group. Its lower bound would apply to growing networks only with a separate argument showing that the required state and failures are reachable.

Suppose the ready network is a chain of `N` devices and the loss limit is at least two. Any subset can leave in the first round: even a departing device has at most two neighbors to lose. No later rewiring can change this if nobody else leaves.

For each device, record its outgoing attempts when it alone survives. Now leave two nonadjacent devices online instead. Until one calls the other, each sees exactly what it saw alone. They need a direct link by snapshot `1 + R`, so one of their two records must contain the other’s ID in rounds `0` through `R`. Different pairs can connect at different times.

[The Lean bound](lean/MeshProtocol/Startup.lean) counts these records for a local machine with fixed choices, symmetric links and the required recovery window. If each record has at most `B` attempts per round, then `N ≤ 2(R + 1)B + 3`: each attempt covers two ordered pairs, and each device gets itself and up to two original neighbors for free. Even unlimited preparation memory cannot make this peak sublinear for fixed recovery time. This counts attempts, including failed ones, not new links or ongoing traffic.

## Can a costly first round still create few links?

Yes. Use the complete ID list from preparation as a circle of `N` positions in sorted order. Each device calls the next `⌊N/2⌋` positions clockwise, including existing neighbors in that range. Each survivor accepts only the closest caller behind it. Neither endpoint closes any link in this round. With no departures, each device receives exactly `⌊N/2⌋` calls, one from each position in the preceding half-circle.

[The one-round proof](lean/MeshProtocol/Semicircle.lean) assumes accepted calls install two-way links. Every pair of survivors has a direction within half a turn. If that call is rejected, a closer caller splits the arc into two shorter arcs. Recursing gives a path at the same snapshot. A device cannot have two outgoing calls accepted: the nearer recipient would also call the farther one and outrank the original caller. Thus each device gains at most two new links, regardless of departures. Inherited links are separate.

This does not initialize every repair rule. With positions 0 through 4 and survivors 0, 1 and 4, the accepted edges are 0–1 and 4–0. The consecutive survivors 1 and 4 in **linear** order need not be linked. A repair rule relying on that edge needs another argument.

## How long can these links last without fresh calls?

Accept the nearest `k + 1` callers instead (all if fewer), and keep those links. For the next `W` transitions after installation, every surviving receiver still has a link to its nearest surviving caller, if any. Otherwise that caller was rejected behind `k + 1` closer callers who all left. Each departure would cost the receiver one loss because the link stayed open until departure. This exceeds the sliding limit even without counting other losses. Installation does not reset the window.

The `retained` theorem in [Semicircle.lean](lean/MeshProtocol/Semicircle.lean) proves connectivity from sorted inboxes, retention and this bound on lost callers. The argument charging the links to the execution is on paper. Extra links can also exclude departure schedules. This buys time for repair within one network; it does not replenish the reserve or bound the diameter.

## Can devices replenish the reserve locally?

For one network, use `r = 3k + 1` and accept the nearest `r + k` callers at startup. Keep the original archive positions fixed. In each later round, look at linked neighbors within half a turn in each direction:

- Keep the first `r + k + 1` linked neighbors in each direction and close the rest. A link selected in either direction is kept locally.
- Send the first `r` clockwise neighbors to each of the first `r` counterclockwise neighbors.
- From the previous round's messages, call distinct unlinked targets within half a turn clockwise. Skip a target if at least `r + k + 1` current neighbors are closer clockwise. Accept all these calls.

There is no need to agree on where to cut the circle. Consider **each** clockwise interval of at most half a turn separately. Within it, number the remaining devices consecutively. At startup every pair at rank distance at most `r + k` is linked: any closer caller lies inside the same interval. After one transition, pairs now within `r` were within `r + k` before it, since otherwise the first endpoint lost more than `k` linked neighbors.

The [interval induction](lean/MeshProtocol/Semicircle.lean) then uses [two consecutive snapshots](lean/MeshProtocol/Band.lean) to renew coverage within `r` indefinitely. Lean assumes the rank loss charges, initial coverage, retention and installation from a surviving common sender. `renewed` combines the intervals at one snapshot: for each nearest short arc, use the interval between its endpoints, now containing only those two survivors.

Why keep more than `r`? An existing link suppresses a call, but either endpoint can close it just as departures make it essential. Keeping only four when `k = 1` loses coverage in [a ten-device example](lab/circle.py), though not connectivity. Lean's `beforeExit` bounds the old distance of any pair needed after a transition. If it exceeded `r + k + 1`, consider the first `r + k + 1` intervening devices. The device at offset `r` is linked to every other one in this block. At most `k` others can leave, even if the observer leaves too. That leaves at least `r` intervening survivors, a contradiction. This is a sufficient width, not a minimum.

The connection to the local rules is a paper argument. Apply the [current-link charge](lean/MeshProtocol/Departures.lean) to the ordered survivors of each interval, with the original budget on the entire execution. Outsiders cannot intervene on a short subarc, so both endpoints retain an existing link within the stated width and the caller never skips a needed missing link on distance grounds. A common sender between the endpoints, within `r` ranks of both, includes them in its two lists. If it survives the send, the earlier endpoint can call in the next round even if the sender then leaves.

After startup, each device sends at most `r²` ID entries per round. Each recipient is among the first `r` predecessors of at most `r` senders by coverage. Any proposed short arc spans at most `2r` ranks at send time, so at most `2r` distinct calls can arrive at one target or leave one caller, including stale attempts. These are paper bounds. Inherited links can still be expensive to inspect and trim. The archive uses linear memory and startup calls still have a linear peak. Even without departures, a large circle with only local links has linear diameter for fixed `k`.

## Can a bridge renew even after both introducers leave?

A candidate uses a larger internal radius `r = 6k + 1`. Split each archive at its introducer. Put the introducer and the next half-turn clockwise in one list, and the remaining positions in the other, ordered counterclockwise from the introducer. Keep these orders even after the introducer leaves. Run a separate bridge for each of the four pairs of lists. A prefix always skips departed devices and stops at the end of its list. This avoids relying on one direction that might be empty.

The [conditional Lean proof](lean/MeshProtocol/Halves.lean) starts with all crossing links from the first `k+1` devices to the opposite first `3k+1`, in both orientations. Every round the narrow end sends the first `5k+1` local IDs over its crossing links. Recipients call the advertised devices in the following round. Keep crossing links and accept all crossing calls. The narrow end becomes the wide end:

- Each device in the new narrow prefix was in the old wide prefix. It receives a list from at least one old narrow sender that survives the send, provided the sender's list still has members after two rounds.
- The advertised list contains the new wide prefix. So the calls restore the required links in the reverse orientation. At the intermediate snapshot, one surviving device in each old narrow prefix suffices.

Here is the paper argument for the premises. Within either list the first `6k+1` form a clique by internal coverage. At most `k` of them can leave per round if the list remains nonempty: count at a surviving member, or at the next device if the whole prefix leaves. Thus each required rank shifts back by at most `k` per transition within this range. A device can recognize membership in the narrow prefix by counting earlier linked members: outside it there are at least `k+1` closer predecessors. Inside it, all required prefix IDs are linked or its own.

To seed the links, wait one round after introduction so internal startup has finished. Exchange the first `6k+1` IDs of each list over the temporary channel, forward the received IDs to the local first `5k+1` in each list (including self where applicable), then call. This takes four rounds including the wait. To spread the local split point, the introducer also tells both local prefixes of length `6k+1` when exchanging lists. Each subsequent round informed narrow members repeat this within their own list. A surviving narrow sender suffices to inform the next narrow prefix. Include the renewal start time with the split point.

All crossing endpoints remain in the first `6k+1` of their lists because ranks only decrease. This bounds crossing degree by `2(6k+1)` and ID entries sent per device per round by order `k²+1`, including repeated lists. These estimates and the transfer from local actions to the Lean premises still need verification. Crossing links can themselves exclude departure schedules.

## Can the result immediately merge again?

For growth **without departures**, splice two cycles instead of maintaining a separate bridge for every introduction. Fix a radius `h ≥ max(1, m − 1)` for founding groups of size `m`. Each device stores its first `h` other devices in each direction, stopping before returning to itself. Ordinary links are exactly the union of those lists. Sorting the founding IDs gives this layout on the initial clique. Later the cyclic order need not follow ID order.

Cut each cycle just after its introducer in the forward direction. Read each resulting segment from the introducer's successor through the introducer itself. Concatenate the two segments and wrap around. No device needs to store this global description.

1. Exchange the first `h` entries of each segment in both reading directions over the temporary channel. For forward reading use the successor list, appending self if short. For reverse reading start with self and continue with predecessors, truncating to `h`.
2. Each introducer forwards the received forward prefix to itself and its first `h − 1` predecessors, with offsets starting at zero. For the reverse prefix use the successor list, appending self if short, with offsets starting at zero. This last self-update matters even for a singleton. In either direction the offset counts local entries before reaching the cut. Unnotified views cannot change because their first `h` entries precede the cut.
3. Insert each received prefix at its offset in the corresponding list and truncate to `h`. Close old links missing from the new union, call missing neighbors and accept the calls. Switch lists at the resulting snapshot.

[Lean checks the list identity](lean/MeshProtocol/Splice.lean): even when the remote segment is short, the old wraparound suffix fills the remaining slots in order. The execution argument is on paper. Each affected reader is directly linked to the introducer. The two endpoints agree on membership because reversing a short arc gives the same distance. Thus no closure vetoes a needed link. The old cycles remain intact until the third transition, then the combined cycle is installed. This gives the same input condition at the deadline, even for repeated introductions at one device. At most `2h` links, incoming attempts, outgoing attempts and incident new links per device suffice; the busiest sender forwards at most `2h²` ID entries in round two. Memory is linear in `h` with shared outgoing lists. The diameter still grows linearly for fixed radius.

Departures invalidate the exact-list induction. For example, with two pairs and radius one, both introducers can leave together after the splice when the loss limit is two. The other two devices are opposite on the four-cycle and become isolated. A wider reserve must also be replenished before repeated losses consume it.

## Can the cycle survive departures during repeated merges?

Here is a paper construction using a common five-round phase counted from the initial snapshot. It needs no size estimate or preparation. Let `H = max(m−1, 25k+1)` and `h = H−10k`. At each epoch boundary, each device stores a prefix in each direction of the current cycle, excluding itself. Each prefix covers at least the first `h` peers (all if fewer), and at most `H`. Links are exactly the union of the two lists at each endpoint. Sorted founding cliques satisfy this invariant.

Every network renews on every epoch, even without introductions. Use the first epoch starting at or after the introduction for the splice. Waiting at most four rounds plus five rounds of work gives a deadline of nine. An earlier finish does not stop renewal. A new introduction at the deadline uses the same phase and state.

1. Send both lists to every neighbor. In each direction, take the farthest entry in the stored list that delivered a packet. Keep the list through that entry and append its list in the same direction. Stop before self or after `H` entries. If nobody replied, use the stored list. **Keep departed IDs in this plan.** It describes the epoch-start order. If the stored list was incomplete, at least one of its last `k+1` entries replied because all were linked. This gives at least `h−k` positions before appending up to another `h` guaranteed positions, enough to reach `H` or wrap. With a complete list, appending necessarily stops at self or the horizon, and no reply is needed.
2. For a merge, exchange segment prefixes as in the departure-free splice, using these frozen plans and width `H`.
3. Each introducer sends its own ID and the remote prefixes to all its ordinary neighbors.
4. Each informed device repeats that packet to all ordinary neighbors on its side. Keep the packet locally too. There have been no ordinary link changes except departures. For both broadcasts, read the local copy first, then received packets in forward and reverse list order, skipping missing transmissions and removing duplicates. Ignore senders outside the lists. This defines what to do even if excessive losses earlier led to an accepted incoming link absent from the recipient’s lists. [Lean](lean/MeshProtocol/EpochRun.lean) checks that restricting collection to actual links and the local copy gives exactly the same ordered inbox as filtering these lists by survival, without assuming the loss bound.
5. Insert the remote prefixes just after the local introducer in forward order and just before it in reverse order. For the introducer itself, prepend in forward order and append in reverse order. Truncate to `H`. Ignore cuts beyond the list. Without a packet use the unchanged plan. Exclude self from the target union even if inconsistent lists contain the reader’s own ID: a device cannot be its own backup. Close only links outside the resulting union, call missing targets and accept all calls. Filter the two plans by the resulting links to obtain the next stored lists.

**Why the notice arrives.** Any affected reader is within `H` positions of the introducer in one direction at epoch start. At distance `d ≤ h` the link is direct. Otherwise offsets `d−h` through `h` along that arc are linked to both endpoints. There are at least `5k+2` such peers. At most `k` leave per transition at the protected introducer, so a relay survives both sends. Thus surviving readers compute the same frozen combined order, including IDs lost during the epoch. Membership in the two-direction union is symmetric, so a needed call cannot face a closure veto.

**Why the reserve returns.** A frozen prefix in the combined order contains part of the reader's old prefix and part of the remote segment. Even if it wraps around a short remote segment, its local entries form one old prefix. Bound each side separately. Use the surviving reader as the local origin and the protected remote introducer as the remote origin (the reverse segment includes that origin). Up to distance `h`, charge exits directly at the origin. For a longer span up to `H`, choose a peer in the same overlap as above surviving all five transitions. It was linked to every other position in the span, and stays linked until departure or the final switch. Charge at most `5k` departures there, including on the switch. Thus at most `10k` entries disappear from any planned prefix. A short complete plan still covers everyone left; a full one retains at least `h` entries. This restores the invariant without resetting any loss window. Before the switch the first `h` old neighbors in either direction lose at most `4k` entries at a surviving reader, so consecutive survivors stay linked. At the switch the new cycle connects all survivors. This gives continuous paths within each network and from the splice onward across the two networks.

[Lean](lean/MeshProtocol/Splice.lean) checks prefix insertion and derives the relay opportunity and reserve loss bounds from installed prefixes, link retention and the sliding budget. For protected sources and no new links during forwarding, Lean also characterizes exactly which packets two local broadcasts leave at each device. A relay that leaves during the repeat cannot deliver its copy. With both notices circulating at once, Lean uses the initial separation of ordinary links to exclude the opposite notice. Starting from installed prefixes on both sides, Lean derives the sender's frozen plans from neighbor replies and proves that every reader in range still present at the decision receives exactly the expected segment contents. Those plans describe the start of the epoch, not who is still online. `History.reserves` proves the installed reserve invariant by induction from founding cliques through any finite sequence of these five-round transitions, with at most one splice per epoch. At every boundary, surviving devices share a cycle exactly when their groups have been joined. The proof uses one loss budget throughout. `History.covering` applies `History.paths` inside each completed epoch, taking link retention from that epoch’s transition. At each snapshot before the final boundary, the installed lists were checked at most four rounds earlier, and surviving pairs already joined at that check have simultaneous ordinary paths. The refresh interval is five rounds, strictly below `τ = 6`. A plan based on the previous check can be five rounds old at installation; filtering by actual links is what renews it. `phaseBounds` checks the nine-round timing for arbitrary start times, including another introduction at the deadline. `History.crossing` fixes the founding groups and a schedule of introducer pairs. For an introduction assigned to its first aligned epoch, it proves paths between surviving members of the two sides from the switch through every later snapshot strictly before the end of the history. Membership comes from earlier scheduled introductions, not from observed connectivity. [Boundary.sequentialPaths](lean/MeshProtocol/EpochRun.lean) starts directly from cliques with matching local ID orders and globally sequential introductions at arbitrary rounds, at least nine rounds apart. It computes a single link trace and proves continuous paths within founding groups and from each switch onward across its inputs, without a final horizon. `Boundary.Batch.Sequential.crossing` also allows independent introductions to overlap. It groups starts by their first usable boundary and proves paths at and after each nine-round deadline for surviving members of the two input networks. A network can start again at its deadline. The proof traces the last earlier introduction involving each input, since an unrelated channel may still be pending. Implementing the trace by local round handlers even on schedules exceeding the loss budget remains a separate obligation. The [simulation](lab/epoch.py) checks selected schedules. The proof uses only the one-transition consequence of the sliding bound; extra links can still exclude schedules.

At most `2H` open links, outgoing attempts (including stale targets), incoming attempts and new incident links per device suffice per round. In fact, `Boundary.Batch.Sequential.decisionPeak` in Lean bounds the **union of distinct call partners** in both directions by `2H`, even when independent introductions overlap. It derives the plans at decision time from the computed trace starting at founding cliques, both during a splice and during renewal elsewhere. Every caller still online then places the recipient in its plan, so the recipient also lists the caller. Count both attempts separately when two peers call each other. The bound includes callers leaving on this transition; it does not follow from a cap on outgoing calls alone. Each device processes at most order `H²` ID entries per round, including simultaneous messages; straightforward list scans and buffered mail take order `H²` work and space. Quiet renewal still exchanges lists but opens no links once the exact radius is installed. With fixed width the stabilized diameter remains linear in population.

For the first round of each renewal, `Sequential.refreshPeak` bounds the two lists sent to each ordinary neighbor: at most `4H²` ID entries outgoing and `4H²` incoming per device, before departures suppress delivery. Send once per neighbor, but count repeated IDs in the two lists separately. For example, with `H = 51`, a full neighborhood of 102 peers each sending two full lists costs 10,404 entries in each direction every five rounds, even without any new links. This count excludes headers and the later merge notices.

**Shorter refresh packets.** Instead of sending both full lists, send just the first `11k` entries of each, still signaling a reply for empty lists. The farthest reply in an incomplete list reaches at least position `h−k`, leaving at most `H−h+k = 11k` positions to fill. In a complete list at most `k` positions follow the last reply, and the sender's list stops contributing at the reader. With no replies the original list is complete. `renewCapped` proves the same frozen plan for one direction given the installed reserve and the loss budget. This reduces the first-round bound to `44Hk` entries each way by the same neighbor count (4,488 for `k = 2`, `H = 51`). The repeated-merge trace proof still uses full packets.

## What remains open

In a network of a million devices, Flood can ask one device to contact 999,999 others in a single round. The [experiments](lab/README.md) explore whether keeping a few nearby devices connected in ID order can reduce that cost. Preserving local links alone doesn't establish that two networks can merge cheaply or that routes stay short.

## Check the proof

With [Lean installed](https://lean-lang.org/install/), run from the repository root:

```sh
cd protocol/lean
lake build
```

In [Flood.lean](lean/MeshProtocol/Flood.lean), `Net.prepared` proves that preparation finishes, `World.single` covers one network and `World.merge` covers the introduction of two networks. The proof concerns the model, not the Java app or end-to-end message delivery.
