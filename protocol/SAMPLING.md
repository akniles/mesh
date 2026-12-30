# Mesh Protocol: a proof that new entries are near-uniform (oblivious environment)

This is the proof of statement (U) from [MIXING.md](MIXING.md) for an environment that does not see the random bits (it is **oblivious**, as in [Model.lean](lean/MeshProtocol/Model.lean)). It follows the plan of the papers named in MIXING.md, section 5, and adapts it to our model.

> Draft, on paper. Every claim is marked: **Proved** (the argument below is complete, given the standard facts that are named), **Sketch** (the idea is right, the details are routine but not written), or **Open** (I do not know how to do it). The open parts are collected in [section 8](#8-what-is-open) and they matter: one of them is a real gap, not a detail.

## 0. What is proved, in one paragraph

Take the algorithm of section 1. Assume the environment is oblivious, the local rule (at most k changes near a node in T ticks), f below the limit of section 3, and **slow growth** (section 2: a new assumption, needed by this proof). Then, with chance at least 1 − ε over the random bits, for every tick before H: the graph of links is a good expander with almost equal degrees, and every new entry of every list is, whatever happened before, in the forbidden set of any node v with chance at most q < 1. With this, the chance that a join fails is bounded as in section 3 of MIXING.md. The proof is an induction over ticks. Its core is a union bound over all sets of nodes, and it is **Proved** except for the places named in section 8.

## 1. The algorithm that is analysed

Only capable nodes are in the graph; ordinary nodes are leaves and are left out.

- **A list.** Every node x has a list of at most ℓ entries. An entry is a node z with which x has a link. A link is used in both directions, so z has x among its neighbours. The neighbours of x are its own entries and the nodes that have x in their lists. A node accepts a link only if it has fewer than ℓ_max links.
- **Refresh.** At every tick every entry is dropped with chance p = 1/τ, independently. An entry that does not answer is dropped within T ticks (this is the requirement on the algorithm that was already in MIXING.md).
- **A new entry** is made by a walker. When x has fewer than ℓ entries it sends a walker that carries the identifier of x. In each of R steps the node that holds the walker keeps it with chance 1/2, and otherwise sends it to a neighbour chosen uniformly among all its neighbours. A step takes at most Δ ticks. After R steps the holder z tries to link with x. The entry is made if the pair is allowed and both nodes have room. If not, nothing is made, and x sends another walker.
- **A new node** copies the list of its contact, drops the entries that are not allowed to it, and then refills its list with walkers.

The nodes use random bits for the three choices: which entry to drop, which neighbour to choose, and whether to keep the walker.

## 2. Assumptions and parameters

The assumptions of the [README](README.md): the local rule (k changes near a node in T ticks), "most pairs are allowed" with f percent forbidden, enough capable nodes, honest nodes. The environment is oblivious. One more assumption is needed:

> **Slow growth.** In any window of W = (R + 2) · Δ ticks, at most a share ν of the nodes join or leave.

**This assumption is not enough, and the gap it was meant to close is an impossibility. See section 8, gap 1.** It is kept here because the proof of the induction uses it for the walkers (the graph must change slowly during a walk). The assumption that is needed for the join is a different one: it limits chains of new nodes, not the share of new nodes.

**The constants.** N is the number of online capable nodes at the tick that is considered. The order in which they are chosen matters; none of them depends on N, only on k, f and the wanted failure chance:

1. f < f\*, where f\* ≈ 0.31 for the plain walk (see lemma 2).
2. ℓ = c · ln N, with c large enough for all the union bounds below (condition (4) of lemma 3 is the strongest).
3. ℓ_max = (2 + γ) · ℓ, where γ is the slack of lemma 4.
4. R ≥ (2 / Φ₀²) · ln(2 · ℓ_max · N / (δ · ℓ)): a multiple of ln N. Φ₀ is the conductance that lemma 3 gives.
5. τ ≥ 8 · R · Δ / η: an entry lives much longer than a walker needs.
6. ν ≤ η / (4 R): a walker meets almost no change.
7. η, δ, γ small constants, chosen once (for example 0.05).

## 3. The good event

For a tick t let V_t be the set of online capable nodes, N = |V_t|, and G_t the graph of their links. The **good event Γ_t** says:

- (a) every x has at least (1 − η) ℓ entries that are alive, and no more than ℓ entries;
- (b) the degree of every node is between d_min = (1 − η) ℓ · (1 + (1 − f)) and d_max = ℓ · (1 + 1 / (1 − f)) · (1 + γ); put λ₀ = d_max / d_min;
- (c) the conductance of G_t is at least Φ₀: every set S of nodes with vol(S) ≤ vol(G_t) / 2 has at least Φ₀ · vol(S) links to the rest. (Here vol(S) is the sum of the degrees.)

**Why these degrees.** If the entries are near-uniform among the nodes allowed to x, the number of entries that point at a node z is about ℓ times the share of nodes to which z is allowed, divided by the share to which they are allowed: between (1 − f) ℓ and ℓ / (1 − f). A node has its own ℓ entries and these incoming ones. So the degrees differ by the factor λ₀ ≈ (1 + 1/(1 − f)) / (1 + (1 − f)), which is about 1.33 for f = 0.25. That λ₀ is not 1 is the reason why the limit of f is 0.31 and not 0.5 (lemma 2).

## 4. Four lemmas

**Lemma 1 (a lazy walk mixes on an expander).** *Standard.* Let G be a connected graph with conductance at least Φ, and π the distribution with π(z) proportional to the degree of z. For a lazy simple random walk, for all x, z and R:

|P^R(x, z) / π(z) − 1| ≤ exp(−R · Φ² / 2) / π_min,

where π_min = min π(z). This is the bound that follows from the Cheeger inequality in the form of Lovász and Kannan, or of Jerrum and Sinclair; see Levin, Peres, Wilmer, *Markov Chains and Mixing Times*, the chapters on the spectral gap and on the Cheeger inequality (I give the form and not the number of the theorem). On G_t, π_min ≥ d_min / (N · d_max) = 1 / (λ₀ N), so the right-hand side is at most δ when R ≥ (2 / Φ₀²) ln(λ₀ N / δ). That is condition 4 above.

**Lemma 2 (the accepted entry).** *Proved from lemma 1.* Suppose Γ_u holds and a walker of x ends at tick u, in a graph that did not change during the walk. Let μ be the distribution of its end. By lemma 1, μ(z) is within the factor 1 ± δ of π(z), and π(z) lies between 1 / (λ₀ N) and λ₀ / N. The entry is made if the pair (x, z) is allowed; call A_x the set of nodes allowed to x. The nodes forbidden to x are at most a share f of V_u. So, for any set T of nodes:

P(the entry is in T | an entry is made) = μ(T ∩ A_x) / μ(A_x).

From this, with the bounds above:

- **upper bound** for T = the nodes forbidden to a node v, which are at most f N: the chance is at most q = ((1 + δ) / (1 − δ)) · λ₀² · f / (1 − f);
- **lower bound** for T = V_u \\ S, where |S| ≤ N / 2 (needed in lemma 3): the chance is at least β = ((1 − δ) / (1 + δ)) · λ₀⁻² · (1 / 2 − f).

q < 1 is the condition on f. For the walk that is plain (no correction for the degrees), λ₀ is the one of section 3. If the entries were exactly uniform and λ₀ = 1, the limit would be f < 1/2. With λ₀ as in section 3, q < 1 holds for f up to about 0.31 (f = 0.3: q ≈ 0.88, f = 0.32: q ≈ 1.02, before the factors of δ). *A walk with the correction of Metropolis and Hastings (a node moves to a neighbour with chance min(1, d(y) / d(z)), so that the stationary distribution is uniform) would give λ₀ = 1 up to δ and the limit f < 1/2. It needs the degrees of the neighbours, which a node learns from them with a delay; I have not checked this.*

**What changes when the graph changes during the walk.** The walk takes at most R · Δ ticks. By the slow growth and the refresh, during one walk at most a share ρ = ν + (R · Δ) / τ + (k · R · Δ) / (T · (1 − η) ℓ) of the links of any node change: ν for joins and leaves, the second term for the refresh, the third for the local rule. Couple the walk with a walk on G_u: at each step the two choose the same neighbour except with chance at most ρ. Then the end of the true walk has a distribution within total variation R · ρ of μ. For the three assumptions above R · ρ is at most 3η. **Sketch**: this changes q by an additive 3η / (1 − f) and β by the same. I write q and β for the new values.

**Lemma 3 (expansion by a union bound).** *Proved, given lemma 2 and the induction hypothesis.* Suppose that every entry that exists at tick t was made at a tick u < t at which Γ_u held. Then, with chance at least 1 − δ′, the conductance of G_t is at least Φ₀ = β (1 − η) / 30.

*Proof.* Take a set S ⊆ V_t with s = |S| ≤ N / 2. Let M be the number of entries in the lists of S: M ≥ s (1 − η) ℓ by (a). Look at the moments when these entries were made. By lemma 2 (lower bound) and because the pairs allowed and the online sets are fixed in advance (the environment is oblivious, so S can be fixed too, and the union over sets below is over fixed sets), each entry lands in V \\ S with chance at least β, whatever has happened before it was made. The indicators that an entry crosses form a sequence with conditional chance at least β. So, by the Chernoff–Azuma bound for such sequences, the number X of crossing entries satisfies

P(X ≤ β M / 2) ≤ exp(−β M / 8).

Some of the entries are dead; by the local rule at most 2k per list. If ℓ (1 − η) ≥ 8k / β, then 2k s ≤ β M / 4, and then at least β M / 4 crossing entries are alive. The union bound over all sets of size s, whose number is at most (e N / s)^s, gives

Σ_{s ≥ 1} (e N / s · exp(−β (1 − η) ℓ / 8))^s ≤ δ′

if β (1 − η) c / 8 ≥ 2 + ln(1 / δ′) / ln N. (Condition (4) of the list of constants.) Then every S with |S| ≤ N / 2 has at least (β / 4) (1 − η) ℓ |S| links to the rest. For a set S with vol(S) ≤ vol / 2 and |S| > N / 2, apply this to its complement, whose size is at least N / (2 λ₀). The conductance is at least β (1 − η) / (4 · (1 + 1 / (1 − f)) (1 + γ) · 2 λ₀), which is at least Φ₀ with Φ₀ as stated: the denominator is below 30 for f up to 0.31 and small γ. ∎

The entries that were copied by a new node from its contact are not new draws. See section 8, gap 1.

**Lemma 4 (degrees).** *Sketch.* Out-degrees are at least (1 − η) ℓ by the refresh and the local rule (at most 2k dead entries, and at most η ℓ / 2 entries are waiting for a walker, by the Chernoff bound for the number of drops during the time R · Δ + T). In-degrees: an entry is made at z with chance at most q_z = ((1 + δ) / (1 − δ)) λ₀² / ((1 − f) N); so the number of entries pointing at z is dominated by a binomial variable with mean at most ℓ · (1 + δ) λ₀² / (1 − f). The Chernoff bound with the union over N nodes and H ticks shows that it is below (1 + γ) times the mean, with chance 1 − δ′, if c is large. The lower bound is the same. The values in section 3 are the solution of the equations that connect the degrees to λ₀ (they are a fixed point, which I computed for f = 0.25 and 0.3 and have not proved to be unique). The cap ℓ_max is never reached, with the same chance.

## 5. The induction

**Theorem.** *Sketch, given the lemmas.* Under the assumptions of section 2, with the constants of section 2 and with a bootstrap (below), for every t < H

P(Γ_t fails and Γ_u held for all u < t) ≤ δ′,

so P(Γ_t fails for some t < H) ≤ H δ′. Take δ′ ≤ ε / (2H).

*Proof.* Every entry alive at t was made at a tick in [t − A, t], where A = τ · ln(2 N ℓ H / δ′) (an entry that has lived longer than that would have been dropped by the refresh, except with chance δ′ / 2). At each such tick u, by the induction hypothesis, Γ_u holds, so lemma 2 gives the conditional chance q and β for every new entry; and lemma 3 gives (c) for t, lemma 4 gives (a) and (b). The only dependence between the entries is through the past, which is what the conditional chances in lemma 3 cover. ∎

**The bootstrap.** For t below a time B = O(R · Δ) the network is the n₀ first nodes, all linked with all (that is the assumption "small networks can grow"). They know each other, so every list is complete and Γ_t holds with ℓ replaced by the size of the network, as long as N ≤ ℓ. The growth from n₀ to a network larger than ℓ must then be slow: this is where the slow growth is needed too. *Sketch.*

## 6. The result for the join

**Corollary.** *Proved from the theorem and section 3 of MIXING.md.* On the event that Γ_t holds for all t < H (chance at least 1 − ε / 2) the statement (U) holds with q = ((1 + δ) / (1 − δ)) λ₀² f / (1 − f) + 3η / (1 − f), and q < 1 for the constants chosen. So the number of entries of the contact w that are in the forbidden set of v is dominated by the binomial variable with ℓ draws and chance q, plus at most K = k τ / T entries that the environment takes offline. The environment is oblivious now, so it cannot choose which entries to take offline: the bound X ≤ X₀ + K of MIXING.md holds even more easily. The union over (v, w, t) is the one of MIXING.md. So every join gets at least k + 1 allowed and alive entries from its contact, except with chance at most ε / 2.

## 7. How the numbers fit together

For k = 3, f = 0.25, ε = 10⁻⁹, N up to 2³⁰, H = 2⁶⁴, and δ = η = γ = 0.05:

- λ₀ ≈ 1.33, q ≈ 0.6 (before the small corrections of δ and η), β ≈ 0.13, Φ₀ = β (1 − η) / 30 ≈ 0.004.
- For the join alone, MIXING.md section 3 asks ℓ ≈ 170 to 300.
- The union bound of lemma 3 asks β (1 − η) c / 8 ≥ 2 + ln(1 / δ′) / ln N, with δ′ = ε / (2H), so ln(1 / δ′) ≈ 66 and ln N ≈ 21: c ≈ 340 and ℓ = c · ln N ≈ 7 000. **This is 25 to 40 times more than the join needs.** The reason is that lemma 3 needs the expansion of every set, even of a single node, with chance 1 − ε / H, while the join needs one list.
- The length of the walker from lemma 1 is R ≥ (2 / Φ₀²) ln(λ₀ N / δ) ≈ 1.2 · 10⁵ · 25 ≈ 3 · 10⁶ steps. **This is absurd for a phone.** The Cheeger bound is very loose: a random graph of this degree has a spectral gap of a constant and mixes in a few dozen steps, and a proof through the spectral gap instead of the conductance would give that.

These constants are consequences of the way the proof is written, not of the problem. They can be improved: split the sets by size (small sets need only a minimal degree, large sets can use fewer entries), use the spectral gap, and use the walk of Metropolis and Hastings (λ₀ = 1). I have not done it. The form is right: ℓ = c · ln N, R = c′ · ln N. The constants are too large to be used.

## 8. What is open

1. **Chains of new nodes. This is an impossibility, not a detail of the proof.** On paper:
   - The environment builds a chain v₁, v₂, …: v_j comes online at tick t₀ + j and gets a contact of v_{j−1}. It allows only the pairs (v_j, v_{j−1}) among the chain nodes, and forbids every other pair among them (a few nodes only, far below f percent of the network). Near v_j there are three changes in two ticks (it comes online, it gets a contact, the next one gets a contact of it), so this is allowed if k ≥ 3.
   - The only way for the identifiers of the old network to reach v_j is along the chain, one hop in at least one delay. If Δ ≥ 2 the chain grows faster than the news: for j larger than about T / (Δ − 1), v_j has not heard of any old node when its bond with the network forms (T ticks after the contact).
   - Then the environment takes v_{j−1} offline. This is one change near v_j. The nodes from v_j on are bonded with the network, but are linked only with each other: the requirement of connectivity is broken.
   - Nothing in this argument depends on the algorithm or on its random bits: the schedule and the forbidden pairs are fixed before the run.
   - So **the theorem is false without an assumption that limits chains of new nodes.** The slow growth of section 2 does not help: the chain is a tiny share of the network.
   - The assumption that closes it: *a node that has not yet been online and bonded for A ticks, with A at least about T, cannot be the contact of a new node*; or, in a weaker form, *the chain of contacts between new nodes is at most d₀ long, where d₀ · Δ ≤ T / 2.* Then every new node is at most d₀ hops from an old node and learns old identifiers within T ticks, and the copies of lists of section 4 are at most k^{d₀} per old contact.
   - **Accepted, in the form "fresh groups are small"** (README; in Lean `FreshGroupsSmall`, part of `Admissible`). A first version said "from tick A on, one of two nodes in a contact is settled". It had two faults, found while closing the start phase: (1) before tick A it allowed any contact graph, so the chain attack works at the start, when every node is fresh and nobody is settled; (2) after tick A it forbade a new small network from forming at all, because two fresh nodes meeting is not allowed. The form of the README allows a fresh group of fewer than n₀ nodes anywhere and at any time, and nothing larger.
   - **The start phase is closed by it.** The world starts with at most n₀ nodes that meet before anyone is settled. A bond needs T ticks, so such a group is a network of fewer than n₀ nodes: it loses none and all pairs are allowed ("small networks can grow"). Choose m ≥ 2 n₀ (m is chosen after n₀, and does not depend on Δ): then T = m Δ ≥ 2 n₀ Δ, and news crosses a group of n₀ nodes in at most n₀ Δ ≤ T / 2 ticks, before the first bond is formed. So the group knows itself when it leaves the protection. After A = T ticks its nodes are settled, and the next fresh group can hang on them.
   - **For the induction** this gives: every newcomer is within n₀ hops of a settled node, and a settled node has had T ticks to learn the network. So the copies of lists of section 4 are at most k^{n₀} per settled contact; a constant, since n₀ is.
   - **Not checked:** a node that goes offline and online often is never settled. Fresh contacts between such nodes can then add up to a large group over a long time (I count only contacts of the last A ticks, which limits this, but I have not worked out what a node that returns remembers). The environment of the README allows it to remember whatever the algorithm stored; the proof must say what is lost on a break.
2. **Delays.** *Analysed, patchable, adds a constant.* A walker has R steps of up to Δ ticks, so it lives R Δ ticks, which is much more than T = m Δ (R grows with ln N, m does not). During this time each node loses up to k R / m neighbours. Two consequences:
   - The list must stay mostly alive: ℓ η ≥ k R / m, that is **m ≥ k c′ / (c η)**, where R = c′ ln N and ℓ = c ln N. So m is chosen last, after c and c′.
   - A walker is lost when a link breaks while it is on it, and nobody reports it. The sender waits (R + 2) Δ ticks and sends another one. At one step a node has at most k changed links (the worst case is that all k come at once), so a walker meets a broken link with chance at most k / d_min per step, and R k / d_min = c′ k / c over the whole walk. This does not depend on N, because R and d_min are both multiples of ln N. An endpoint that survived is distributed as before up to this chance (the environment cannot see which links the walker takes), so **c ≥ c′ k / δ**. (An earlier version of this note had a factor R more; it was an error of mine.)
   - The order of the constants is therefore: f gives Φ₀; Φ₀ gives c′; c′ and δ give c; c and c′ give m; k, f and m give n₀. The circle closes, because c′ does not depend on c and Φ₀ does not depend on c.
3. **The constants.** Section 7: the union bound makes ℓ 25 to 40 times larger than the join needs, and the Cheeger bound makes the walker millions of steps long. With the new condition c ≥ c′ k / δ the product is worse: c · c′ is about 10⁷ · 10⁵. This is a finite constant, so the theorem stays true, but the numbers are useless on a phone. A sharper proof (spectral gap, sets split by size) is needed before a budget is fixed. **The budget for a weak device cannot be fixed yet.**
4. **The degrees (lemma 4)** are a sketch. The fixed point has to be proved to exist and to be stable.
5. **The first ticks.** The start of the world is closed by "fresh groups are small" (gap 1). What remains is the growth from n₀ to ℓ nodes. While N ≤ ℓ + 1 every node holds all its allowed peers, the graph is dense (every node is forbidden to at most f percent), and lemma 3 is trivial. Between ℓ and ℓ² the lists are a large part of the network and the lemmas hold with ℓ replaced by min(ℓ, N − 1). Sketch only.
6. **The condition on the dead entries.** A node pings each of its at most ℓ_max links every T / 2 ticks, with a timeout of 2 Δ (the delays are bounded, so a timeout is never wrong). This is at most 2 ℓ_max / T packets per tick on average. *Patchable.* The peak is in the next item.
7. **New: nodes do not know N.** The list size ℓ = c ln N, the walk length R = c′ ln N and the size caps all use N, and a node holds only ln N identifiers. It has to **estimate ln N**. The plan: every node draws a random label (a geometric variable, from its random bits), and the maximum of the labels is spread to the neighbours with the link pings. The maximum is log₂ N ± O(1) with a high chance; a dead maximum decays by ageing. The estimate lags behind a growing network: N can grow by a factor of k + 1 per T ticks and the news travels along the diameter in about ln N / ln ln N delays, so the lag is a factor N^{ε′} with ε′ about ln(k + 1) / m, and m is large. So the estimate is at least ln N / 2, and at most ln of the largest network so far, which is what the limits allow. *Plan, not written.* It is another random quantity in the proof.
8. **New: the limits hold always, but a walk is random.** `WithinLimits` is stated for every outcome of the random bits, and by chance a node may receive any number of walkers at one tick. The algorithm must **drop walkers above a cap** P(n), and also refuse links above ℓ_max. A dropped walker is a lost walker (item 2). The chance that a cap is hit at all is a Chernoff bound (the load has a mean of η ℓ / (8 Δ) times a constant) and goes into ε with the union over nodes and ticks. *Patchable.*
9. **New: merging two large networks.** *The least clear part.* After a contact between u in A and v in B and T quiet ticks, every pair (a, b) is bonded and must be connected, even after the environment removes a set in which each node has at most k removed neighbours. The walkers cannot help: the graph of A ∪ B has a tiny conductance and a walker does not cross. What can be done is an epidemic: v tells its neighbours the list of u, and they link to allowed entries and tell their neighbours, and so on. After T = m Δ ticks, about ℓ^{m/2} nodes on each side have cross links; the environment cannot remove them all, because v has at most k removed neighbours, and the same holds at each hop. The epidemic then reaches both networks in about ln N / ln ln N delays and the walkers take over. This needs: (a) a proof that the epidemic survives sparse removals (a branching process with factor ℓ − 2k ≫ 1 on an expander), (b) enough packets (each node sends ℓ messages once per merge, which is within P(n), but several merges at the same time must not exceed the cap), (c) m ≥ about 6 so that the first cross links exist at the bond time. *Sketch, no proof.* This was the risk that ALGORITHM.md named, and it is still the riskiest part.
10. **New: the long walk makes the repair time long.** This is a consequence of the constants, and it is the most important number for the budget. A list entry lives τ ≥ 8 R Δ / η ticks, and in this time the environment may take k τ / T of the entries away. The list must survive this: η ℓ ≥ k τ / T, that is **T ≥ 8 k R Δ / (η² ℓ)**, so m ≥ 8 k c′ / (η² c). With the constants of section 7 (Φ = 0.004, and the corrected walk length R = (8 / Φ²) ln(…), that is c′ about 6 · 10⁵; c about 340; k = 3; η = 0.05) this gives **m of about 10⁷**: the guaranteed repair time T = m Δ is ten million delays. The theorem is still true (m is a constant), but a node that joins is guaranteed to be connected only after ten million delays. The way out is a shorter walk, i.e. a larger conductance Φ: a random graph of this degree has Φ of a constant, and a proof through the spectral gap of the sampled graph (not through the union bound over sets) would give R of a few hundred and m of a few thousand. This is the first thing to improve; it is a proof of the second eigenvalue of a graph made of adaptive samples, and it is not in Mathlib.
    **Recomputed with the finished bricks.** The factor 30 in Φ = β (1 − η) / 30 came from my first version of lemma 3 and is not needed. The expansion brick (Expansion.lean) gives at least (β / 2) ℓ |S| leaving entries for every small set S, and a node has at most d_max = (1 + 1 / (1 − f)) (1 + γ) ℓ links, so **Φ = β ℓ / (2 d_max) = 0.13 / (2 · 2.45) ≈ 0.027** (for f = 0.25, δ = η = γ = 0.05). Then 8 / Φ² ≈ 1.1 · 10⁴ and R ≈ 3 · 10⁵ (c′ ≈ 1.4 · 10⁴ instead of 6 · 10⁵). The list size from the brick is ℓ β² / 2 ≥ ln N + ln(2 / δ′), so ℓ ≈ 10 000 (c ≈ 490). Then **m ≥ 8 k c′ / (η² c) ≈ 3 · 10⁵**, forty times better than before and still too large. What is left to gain: β (the Metropolis walk makes it about 0.25, and Φ about 0.054, a factor of 4 in R), η (a larger η, say 0.2, gives a factor of 16 in m, at the price of a thinner join), and the factor 8 of the lazy walk (a proof through the spectral gap instead of the conductance).
11. **New: the entries that are alive are not a fair sample of the entries that were made.** This is the next step after the Lean bricks, and the place where they meet the model. The expansion brick counts leaving entries among entries that are all present, each with a near-uniform conditional law given the past. The graph at tick t consists of the *current* entry of each slot, and "current" depends on the future of the entry: it is replaced early when its target goes offline or when its refresh coin falls. The coin is independent of the target and only thins the entries; the removal of the target is fixed by the environment before the run, and so it removes the entries whose target is in a fixed set X_t. The law of a current entry is then the law at creation restricted to the nodes that survive until t, with mass at most (1 − ρ) lost, where ρ ≤ the share of nodes that go away in time τ, which is ≤ η by the local rule. So q grows by a factor of 1 / (1 − ρ) and β falls by a factor of (1 − ρ): a constant. This is a patch on paper and it needs one more lemma in Lean (a *thinning* lemma: the same expansion bound for entries selected by a rule that depends on the target only through a fixed set, and on independent coins).
    **Numbers with the proved forms** (f = 0.25, δ = γ = 0.05, k = 3, N = 2³⁰, ε = 10⁻⁹, H = 2⁶⁴; the formulas are those of the Lean files EntryLaw, Expansion and Conductance, and the thinning of item 11 with β_alive = (1 − η)(β − q_dead), where q_dead is the forbidden mass of the η share of nodes that went away):

    | η | λ = d_max / d_min | q | β | β_alive | Φ | walk length R | list ℓ | m ≥ 8 k c′ / (η² c) |
    |---|---|---|---|---|---|---|---|---|
    | 0.005 | 1.41 | 0.52 | 0.161 | 0.150 | 0.031 | 2 · 10⁵ | 7 800 | 3 · 10⁷ |
    | 0.01 | 1.41 | 0.52 | 0.160 | 0.138 | 0.028 | 2 · 10⁵ | 9 200 | 6 · 10⁶ |
    | 0.02 | 1.43 | 0.53 | 0.158 | 0.114 | 0.023 | 4 · 10⁵ | 13 000 | 2 · 10⁶ |
    | 0.05 | 1.47 | 0.54 | 0.154 | 0.043 | 0.009 | 3 · 10⁶ | 96 000 | 3 · 10⁵ |

    So the repair time is between 10⁵ and 10⁶ delays whatever η is chosen, and the list is thousands to ten thousands of entries. The proof is fine; it is the constants that are not usable. The loss is in the factor 8 / Φ², in the union bound over all sets, and in the small β (f = 0.25 and λ = 1.4 take most of it).
12. **Not in Lean.** Nothing here is in Lean. See the plan below.

## 9. How much Lean this is

I count what a proof in Lean of `Solvable` needs. The Chernoff bound for a binomial variable and the infinite product measure are in Mathlib; the rest is not.

| Part | Needed | Size (my estimate, lines of Lean) |
|---|---|---|
| The algorithm as one `Protocol` (lists, walkers, pings, caps, size estimate, merge epidemic) | definition | 1 000 |
| Bookkeeping of an `Execution`: what a node knows, which packet is which, delays, bonds | invariants of the model | 3 000 |
| Chernoff–Azuma for dependent entries (martingale over ticks) | probability | 1 500 |
| Mixing of the lazy walk on an expander and its stationary distribution | spectral graph theory (not in Mathlib) | 3 000 |
| Expansion of the random link graph by a union bound over all sets | combinatorics and probability | 2 000 |
| Degrees and the fixed point (lemma 4) | analysis | 1 000 |
| Join, repair after removals, merge epidemic | graph theory | 3 000 |
| Size estimate, caps, constants | probability | 1 500 |
| The induction over ticks that joins everything | glue | 2 000 |

**Done so far (checked, no `sorry`):** `lean/MeshProtocol/Bricks/Mixing.lean` (846 lines): a lazy walk on a finite weighted graph with conductance at least Φ ≤ 1 has |Pᵗ(x, y) − π(y)| ≤ √(π(y) / π(x)) · (1 − Φ² / 8)ᵗ, and the total variation distance is at most ε after (8 / Φ²) ln(1 / (ε √π(x))) steps. The constant is Φ² / 8, not Φ² / 2 as I wrote in section 7: the lazy walk has half the conductance. `lean/MeshProtocol/Bricks/Azuma.lean` (322 lines): for variables in [0, 1] with conditional mean at most q, the tail of the sum is at most exp(−2 a² / n) (Hoeffding) and at most the Chernoff bound with relative entropy. Both took much less than my estimate (1 168 lines against about 4 500).

About 18 000 lines, which is the work of a research group for months, not of one session. No part is known to be impossible. The parts that are risky are the merge epidemic and the constants.

## 10. The merge of two large networks, in more detail

*Sketch. This is the part that I feared most, and I found no impossibility in it.* Two networks A and B, each a good expander. At tick s the node v of B is given the identifier of the node u of A. The pair (u, v) stays allowed and both stay online for T = m Δ ticks, and then every a in A is bonded with every b in B (bonds pass from node to node), and the links of A ∪ B must connect them at every tick from s + T.

- **What can be done in T ticks.** The walkers cannot help, because the conductance of A ∪ B is about (links between A and B) / vol(A), and that is tiny. What can be done is an *epidemic of cross links*. At s + Δ the link v–u is open. At s + 2 Δ each of u and v has sent its list to the other. Every node that learns a list of the other network links to one allowed entry of it (the entry is allowed with chance at least 1 − q), and tells its neighbours the same, once. After T ticks both sides have about ℓ^{m/2 − 3} nodes with cross links.
- **Why the environment cannot cut them.** The environment is oblivious and removes a set in which each node has at most k removed neighbours per T ticks. The cross links of the first round start at the (1 − η) ℓ neighbours of v, at most k of which are removed, and end at entries of the list of u, at most k of which are removed. So at least (1 − η) ℓ − 2k cross paths that share no node are left at the first round, and each next round multiplies their number by about ℓ − 2k.
- **Why it keeps growing.** A cross link is lost when one of its ends goes away; in the next window the environment can again remove k neighbours of each node, but the epidemic goes on faster: the growth per delay is ℓ − 2k ≫ 1, the loss per window is k. So the number of cross links is a branching process with a factor much larger than 1 and a loss that is small; it dies out only with a chance that goes into ε. It covers both networks after about ln N / ln ln N delays, and after this the walkers see an expander again.
- **What the bond needs.** The bond forms at s + T, so the first cross links must exist before it: **m ≥ 6** (the list goes to v and back, the first round, the second round, the delay of opening a link). It is one more lower bound on m, and m is chosen last.
- **The limits.** A node sends the list to its ℓ neighbours once per merge it takes part in, and a node that already has a cross link to the other network does not forward it again. The environment can make many merges near one node only as far as the local rule allows (a contact is a change near both of its nodes), so the load is at most k merges per node per T ticks, each costing ℓ packets: within the price.
- **What is not shown.** The branching process on an expander with removals is the same kind of argument as lemma 3 (a union bound over sets) but I have not written it. The case of three networks merging at the same time is the same with more bookkeeping. A node that goes offline in the middle of an epidemic is a removal and is counted.

## 11. The order of the rest of the Lean work

The constants are not the aim now: the proof is. So every choice below is the one that is **easiest to prove**, not the one with the best constants.

**Done** (in `lean/MeshProtocol/Bricks/`, no `sorry`): Mixing (a lazy walk with conductance Φ mixes), Azuma (the tail of a sum of conditionally bounded variables), Expansion (every small set has many leaving entries), Conductance (conductance of the graph of entries), Coupling (a walk along slightly different kernels), EntryLaw (the endpoint law, the forbidden mass and the escape mass of an allowed set).

**In progress:** ExpansionAlive and ConductanceAlive (the same with dead entries), Robust (an expanding graph stays connected after a locally sparse set is removed).

**Next, in this order:**
1. *The walker on a changing graph.* Use the **coupling** (Coupling.lean), not the contraction: the graph at each step is compared with the graph at the launch, and the sum of the differences R · ε must be small. This forces the entries to live much longer (τ proportional to R², not to R) and T to be longer. It is the simplest proof, and the price is a larger m, which we have agreed not to count.
2. *The algorithm as one `Protocol`*, as simple as possible: list, walker, refresh, ping, caps. The size of the network is a *given constant* in the first version of the proof (the nodes are told ln N); the estimate of ln N (item 7 of section 8) is a separate step afterwards.
3. *The invariants of an `Execution`*: what is in the memory, which entry has which creation tick, which walker is where. This is the largest part.
4. *The abstract list dynamics:* a process in which every entry has a conditional law that satisfies the bounds of EntryLaw, and the induction over ticks that shows that the good event holds at every tick with chance 1 − ε (one union bound over ticks).
5. *Join, repair, merge* from the good event, using Robust.
6. *Packets and memory limits* with the caps.
7. *The size estimate.*
