# Mesh Protocol: how the Lean proof of `Solvable` is built

This is the plan for the part of the proof that lies between the finished bricks (`lean/MeshProtocol/Bricks/`) and the theorem `Solvable` (`lean/MeshProtocol/Model.lean`). The order is chosen for **the easiest proof**, not for the best constants.

## What is done

Nine files in `Bricks/`, about 2 600 lines, no `sorry`. They are about graphs and chances only, and do not mention the model:

| File | What it says |
|---|---|
| Mixing | A lazy walk on a graph with conductance Φ is, after t steps, within (1 − Φ²/8)ᵗ of its stationary law |
| Azuma | A sum of variables in [0, 1] with conditional mean ≤ q has a Hoeffding and a Chernoff tail |
| Expansion, ExpansionAlive | If every entry of a node in S leaves S with conditional chance ≥ β, then with chance ≥ 1 − δ every small S has ≥ (β/2) ℓ \|S\| leaving entries (also when some entries are dead) |
| Conductance, ConductanceAlive | Many leaving entries and a bound on the degree give the conductance of the graph of entries |
| Coupling | A walk along kernels that differ from a fixed one by ε in each row is within R ε of the fixed walk |
| EntryLaw | After enough steps the endpoint is within (1 ± δ) of the stationary law, and conditioned on "allowed" it keeps the forbidden mass small |
| Robust | An expanding graph stays connected after a removal in which every node has ≤ k neighbours, if k < γ |

## What is left, in order

**1. The algorithm as one `Protocol`.** As simple as possible. In the first version a node is *given* the number ln N (the estimate of it is a later step). Parts: a list of slots, a walker (message with a counter), a refresh coin, a ping with a timeout, caps (a node drops walkers above a cap and refuses links above a cap). Nothing is tuned.

**2. The invariants of an `Execution`.** For every slot (x, i) and tick t: the current entry (or none), the tick when its walker was launched, and whether it is alive. For every walker: where it is. These are definitions and lemmas that read the memory of nodes; they are long but not deep.

**3. Ideal entries and the coupling.** Here is a real obstacle, found while reading the bricks against the model:

- The brick of Expansion needs each entry to be measurable after its own step and to have a conditional chance ≥ β *given the earlier entries*. But a walker takes R Δ ticks, other walkers start and finish meanwhile, so the order of *completion* is not the order of *launch*, and the endpoint is not determined when the next walker starts.
- The fix: for every launch define an **ideal endpoint** by a walk on the graph *frozen at the launch tick*, using its own bits. Order the entries by launch. Then the ideal endpoint of launch j has the right conditional law given the earlier ideal endpoints (the frozen graph at launch j is built from entries that were launched and finished before, and these have smaller indices). Expansion applies to the ideal entries.
- The actual endpoint equals the ideal one except when the graph changed too much during the walk. This is the Coupling brick, with the kernels of the changing graph against the kernel of the frozen one. A bound on the change of the graph during one walk is part of the good event, and it is the reason why an entry must live for τ ≫ R² Δ ticks.
- The actual entries differ from the ideal ones in at most an η share of each list (a Chernoff bound over the slots of a node; Azuma).
- The walkers use bits at the place and the tick where they are, so the bits of one walker are independent of the bits that change the graph in the meantime. This independence has to be stated and used (the index sets of the bits are disjoint).

**4. The thinning.** The graph at the tick t consists of the *current* entries; "current" depends on the future of the entry (replacement when the target goes away). The environment fixes the removals before the run, so the law of a current entry is the law at creation restricted to nodes that survive until t, with the mass of the others (at most ρ of the nodes) removed. This changes q and β by constants (SAMPLING.md, section 8, item 11). The brick ExpansionAlive was made for it.

**5. The abstract dynamics and the induction over ticks.** A process with slots, and an event Γ_t ("every list has ≥ (1 − η) ℓ alive entries, the degrees are bounded, the graph of entries expands, the graph changes slowly during a walk"). The theorem: P(some Γ_t fails, t < H) ≤ H δ′, by a union bound over ticks, where each step uses the bricks. This is a statement about the abstract process; no `Execution` in it.

**6. From Γ_t to the requirement.** Connectivity of bonded nodes: Robust with k < γ (the local rule). Join: a new node copies the list of its contact; at least k + 1 entries are alive and allowed to it, by the Chernoff bound on one list (Azuma) and a union bound over (v, w, t). Ordinary nodes: leaves with ≥ k + 1 links. Merge: the epidemic of cross links (SAMPLING.md, section 10), with Robust applied at each hop.

**7. The limits** (view, memory, packets, always): the caps give them for every outcome of the bits; the chance that a cap is hit goes into ε.

**8. The size estimate** that replaces the given ln N.

## The size estimate (step 8) is not optional

After the correction of the order of quantifiers in `Solvable` (the price does not depend on the set of identifiers) the list size ℓ cannot be a constant of the algorithm: for a small network a node would hold more than c · (1 + log₂ n) identifiers. So ℓ must follow ln N. The plan, which I believe works and have not written:

- Every capable node draws a label at its first wake: the number of leading zero bits of its random bits (geometric with 1/2). Every node keeps the largest label it has heard of, and sends it with every ping. A new node copies it from its contact.
- The largest label is about log₂ of the number of nodes that ever were online. It does **not** decay when a node leaves, and this is fine: an **over**-estimate costs only a longer list, and the limit is c · (1 + log₂ n) with n the largest network so far, up to the number of nodes that ever were, which is at most n · H. So c depends on H, and the price is chosen after H.
- An **under**-estimate is the danger. The largest of N labels is at least log₂ N − log₂(ln N + 44 + ln H) except with chance ε / (N H) (the chance that no label is large is (1 − 2⁻ˢ)ᴺ). The news travels along the diameter in about ln N / ln ln N delays, and the network can grow by a factor of k + 1 in T ticks, so the lag costs a factor N^{ln(k+1) / (m ln ln N)}, small for a large m.
- The node uses ℓ = c₀ · ln of its estimate. Lists of different lengths in one network: the Expansion brick needs *at least* ℓ_min entries per node and a bound on the degrees, so it has to be generalised from "exactly ℓ" to "between ℓ_min and ℓ_max".

## About the connectivity (step 6)

Not all online capable nodes are in one component: two networks that have not met are two components, and a bond only exists after a contact and T quiet ticks. So the invariant is not "the graph is connected" but "every component of the link graph is an expander, and two nodes that are bonded are in the same component". For the induction of `Bonded`: *self*: trivial; *keep*: a component stays one by Robust; *contact* and *back* (the join and the merge): the link graph of the two networks must be joined by T ticks after the contact, which is the epidemic of SAMPLING.md, section 10; *trans*: a path through the middle node.

## The invariant of the induction: what I found when I tried to write it

I tried to write the good event Γ_t for an execution of the algorithm, and the first thing that does not fit is **the network**.

- A network (a class of bonded nodes) is not an expander when it has just been formed by a merge. The expansion of two merged networks A ∪ B comes only after the epidemic of cross links has covered both, which takes about ln N / ln ln N delays, much more than T = m Δ for a large N.
- The environment can start a new merge in the same class every T ticks (contacts between settled nodes of different networks are not limited by "fresh groups are small"). Then a class is **never** an expander as a whole, but a chain of about ln N / (m ln ln N) blocks, each pair of neighbours joined by a young cross structure. The invariant would have to be "a chain or a tree of expanders with robust joints", and the induction would have to interleave the epidemic with the merges. This is possible (I see no impossibility: each joint has its own T ticks of epidemic before its bond forms, and the cross structure grows faster than the environment can remove it), but it is a much heavier invariant than "the graph expands".
- **A proposal for an assumption that removes this** (it limits the environment, it does not change the truth of the theorem, I believe): **merges are rare.** After a contact between two settled nodes of different networks, no node of the new network is the end of another contact between settled nodes of different networks for W(n) ticks, where W is a polylog function that the algorithm chooses (it is part of the price, the same as the time to settle S(n)). Then at every tick every class is either an expander, or two expanders with one epidemic in progress. The invariant becomes: "every class is an expander, or is two expanders A, B with a cross structure that is at least as large as the epidemic of the age of the merge says". The assumption is reasonable for a messenger (a human starts a merge of two big networks, not a machine every few seconds), and it can be dropped later by the heavier invariant.
- It needs a new field in the price (the length W of the quiet time) and an assumption in `Admissible`; both are small.

The other thing that I learned: the proof must show **short paths** too, not only connectivity, since `failure` includes `ShortPaths`. This is the diameter of an expander, O(log N / log(1 + γ / d)), a separate lemma (not yet ordered).

## What can go wrong

The places where I expect the next hole: (3), the independence of the bits and the order of the launches; (6), the merge, where the cross links must exist at the tick T after the contact; and (7), where "always" and a random walk meet.
