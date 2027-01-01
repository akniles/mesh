# Current research target: [S1 — постановка](SIMPLE.md)

The general model below is deferred. Do not resume its parameter sweeps.

## Mesh: general contract — temporary channels (2027-01-01)

This supersedes the symmetric and directed-ID tasks. `MeshProtocol/ChannelContract.lean` specifies the observable contract. The execution, admissibility and probability layer still needs porting; `Mesh.NAT.Solvable` is historical. First study Flood without resource limits.

## Transport

* Time is discrete, Δ > 0. `Introduction(s,u,v)` supplies a bidirectional external channel throughout [s,s+T], with both endpoints online. Both learn each other's current descriptors. They can exchange packets with the usual Δ bound, including delivery at s+T. No direct internet dial between them is implied. Use the channel for communication, never as an ordinary edge in the success predicate. An ordinary path must occur by s+T, not necessarily exactly at s+T. No further introductions may be required.
* `Id` is permanent. Own, introduced, linked or received IDs can be retained and forwarded; no guessing or free directory. Count descriptors and traffic, including on external channels. In Lean specialize the address parameter to `Unit` so a descriptor is just an ID.
* `CanDial(t,u,v)` is effective directed reachability given the target ID, including address resolution. If resolution fails, that direction is absent, including in density and return tests. It does not disclose an unknown ID or depend on protocol memory. Successful opens require the target ID at initiation, same endpoint sessions through completion, and this direction throughout the actual handshake. Given those conditions and acceptance throughout [s,s+Δ], the indexed request must complete by s+Δ. `Linked` is symmetric. Keep ordinary links until offline, explicit close or an exogenous break. Loss of dialability alone does not close one. Replace maintenance-availability failures in FewChanges by actual exogenous breaks; no unbudgeted forced losses. Preserve oblivious inputs, including breaks and addresses, across random tapes.

## Physical scope and obligations

* At maturity s+T an introduction joins the logical classes. Keep self, symmetry, transitivity and survivor persistence. Keep the return obligation with effective directional reachability. Retained IDs remain usable across sessions when the direction is available. The old stale-address witness concerns only the more detailed transport variant.
* For each nontrivial cut A|B of the current obligation class at t, at least pct/100 of A×B must admit **one fixed direction** throughout [t−T,t] (truncated at zero). Count each pair once. This is physical potential, independent of stored descriptors. No free new links. Keep the capable quota above threshold and outgoing reachability to capable targets.
* Small groups can exist without a capable member. No automatic clique. Keep the small-group departure protection, not pairwise availability. The same cut test bounds the scope of the guarantee at every size: two isolated phones with no dial direction can use a temporary channel, but lasting integration is outside the guarantee. Do not count the channel toward density. Check explicitly that two phones in different sufficiently reachable groups can introduce their groups without dialing each other.
* Carry over k, TwoOrigins, RareMerges, fresh/mixed size limits and JoinWindow cooldown on external introductions only. No cooldown on internal repairs. Distinguish an inadmissible history from failure. Check non-vacuity across all tapes.

## Success, for every pair and full window before H

T=mΔ, R=rΔ, constants independent of n,H,Id. Use ChannelWindowTarget.lean (WindowRecovery, WindowSuccess), not exact-onset Recovery. For each new pair obligation at d < H choose a tick a in [d−T,d] with an ordinary path. From a, every full [t,t+R] before H through the same obligation episode must contain an ordinary path, including windows before or crossing d. Do not require bond before d. No reset after another failure. If bonded throughout [t,t+S(n)+R] and size so far through its end is at most n, require a path of length ≤ L(n) at some tick in [t+S(n),t+S(n)+R]. At R=0 recover the instantaneous version. These are pairwise, not simultaneous, and do not by themselves prove message delivery. Keep polylog S,L and the old resource, randomness and error quantifiers in the full stage.


## Simultaneous break and completion (adopted)

Under online/no-close gates the required transition is `(old ∧ ¬broken) ∨ finish`. `Near` charges breaks of old links. The former rule `¬broken ∧ (old ∨ finish)` permitted unbounded free vetoes of new completions (ChannelVeto). Breaks remove the previous connection, not a handshake completing now. This strengthens transport at coincident events. A fresh finish must still be derived from an indexed action; no new knowledge or deadline changes.
