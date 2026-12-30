# Mesh Protocol: can the neighbours be kept mixed?

This note works on one question from the [theorem to prove](README.md#the-theorem-to-prove): a new node v enters through a contact w and has to get k + 1 links with nodes that are allowed to it. Everything is on paper. Nothing here is proved in Lean.

> Draft. One step is proved on paper, one is reduced to a plan, and the plan has not been carried out. See [Where this stands](#where-this-stands).

## 1. The question

A new node v has one link, with its contact w. If w leaves, v is alone but still bonded with the network, and the requirement is broken. So v must get more links at once. It asks w for the list of its neighbours (ℓ entries) and tries to link with them.

Up to f percent of the online capable nodes can be forbidden to v. Call them **the forbidden set of v**. The environment knows the algorithm and chooses the contact w and the moment. It sees what has happened, but not the random bits of the future. If it finds a w whose list is full of the forbidden set of v, v stays with one link.

**What the list must satisfy.** For every new node v, every contact w and every tick, the list of w has at least k + 1 entries that are online and allowed to v, except with a chance so small that the sum over all possible (v, w, tick) is below ε.

## 2. Three designs and what breaks them

**A list taken from the contact.** A new node copies the neighbours of its contact, and learns more from them. Then all the neighbours, their neighbours and so on sit in one region of the network, and the lists in the region are alike. The environment forbids that whole region to v (it is small, so the rule "at most f percent" holds) and picks a contact inside it. *Breaks.*

**A list by order of identifiers**, for example the nearest identifiers on a ring. When a neighbour leaves, the next identifier takes its place, and everybody knows who that is. The environment decides who is online, so it switches off the nodes around w that are not in the forbidden set of v, and brings in the nodes that are. Every switch-off near w is a change, and at most k are allowed per T ticks, but the attack needs only a few dozen windows. *Breaks.*

**A list of random samples.** Every entry is a random node of the network, and it is replaced by a new random sample when it has lived τ ticks or has died. The environment cannot predict who the replacement will be. This design survives the next section.

## 3. What is proved on paper: one list

**What we assume about the entries** (section 4 is about why it may be true): the entries of the list of w are produced by random walks, and

> **(U)** whatever has happened before, a new entry of w is in the forbidden set of v with chance at most q = λ · f / (1 − f), and q < 1.

Here λ ≥ 1 says how far the walk is from uniform: λ = 1 means that the new entry is a uniform choice among the online capable nodes. The online capable nodes allowed to w are at least a share 1 − f of all online capable nodes, and the forbidden set of v is at most a share f of them. So for a uniform sample the chance is f / (1 − f), and this needs f < 1/2.

**What the environment can do to a list.** Taking a node offline makes the entry be drawn again. It is one change near w, so at most k per T ticks, and at most **K = k · τ / T** during the life of the list. Every such change can turn at most one entry from allowed into forbidden. So the number X of entries in the forbidden set of v is at most X₀ + K, where X₀ counts the entries whose first draw is in the forbidden set.

**The chance of X₀.** By (U) each first draw is in the forbidden set with chance at most q, whatever has happened before. This is enough, and the draws need not be independent: the number of such draws is dominated by the binomial distribution with ℓ draws and chance q.

Let at most 2k entries be dead at any moment. The algorithm must notice a dead neighbour within T ticks; this is a requirement on the algorithm, not shown.

**The result.** The join fails only if X > ℓ − (3k + 1), so the chance of failure is at most P( Bin(ℓ, q) ≥ ℓ − 3k − K ).

**The sum over all cases.** The environment chooses v, w and the tick after it has seen the lists, so we add the chances over all candidates for v, all candidates for w and all ticks (at most H). Let N be the number of nodes that ever exist. Then there are at most N² · H cases, and each must fail with a chance of at most ε / (N² · H). For one network N ≤ n · H, which for n = 2³⁰ and H = 2⁶⁴ gives about 2⁻¹⁹⁰ · ε. With many separate networks N can be larger than n, and then log N takes the place of log n in the size of the list. This has to be looked at.

**Numbers** (k = 3, λ = 1, exact binomial; the chance of failure per case is below 2⁻²⁰⁰):

| f | 10% | 25% | 33% | 40% |
|---|---|---|---|---|
| ℓ for τ = T | 92 | 172 | 264 | 456 |
| ℓ for τ = 4T | 108 | 200 | 304 | 520 |
| ℓ for τ = 16T | 168 | 292 | 436 | 732 |

For a fixed ε, ℓ grows as log(n² · H² / ε) / log(1 / q), which is O(log n) with a constant that contains log H and log(1 / ε). The list grows fast when f comes near 1/2 (or when λ · f / (1 − f) comes near 1).

## 4. What is not proved: (U)

(U) says that a new entry looks like a uniform choice of the whole network, whatever the environment has done before. A node has no list of the whole network, so the entry comes from a **random walk**: a request goes from w to a random neighbour, from it to a random neighbour of its own, and so on for R ≈ log n steps, and the node where it ends is the entry. If w is not allowed to link with it, the entry is dropped and the walk is run again; the accepted entries are then uniform among the nodes allowed to w, up to the same λ.

**When the walk is near-uniform.** The graph of links must (a) expand well, so that the walk forgets where it started within R steps, and (b) have degrees that are about equal, since a walk visits a node in proportion to its degree. If the degrees lie between ℓ/2 and the limit ℓ_max that the small view allows (a node does not accept a link when its list is full), then λ ≤ 2 ℓ_max / ℓ, and a constant λ follows.

**The invariant to prove.** At every tick:

> **(G)** among the online nodes, every node has at least ¾ of its entries alive, and the graph of links is a good expander.

**The plan of the proof,** by induction over ticks:

1. If (G) holds at tick t, a walk that starts at t ends at a near-uniform node, with λ as above. This is the standard bound for a random walk on a graph with expansion, and it also holds when the starting point is chosen by the environment.
2. So every entry produced after t satisfies (U) given the whole past, which is section 3.
3. Between t and t + τ the environment changes at most k · τ / T entries near every node, so ¼ of ℓ is lost only if ℓ > 4kτ / T, and an expander loses its expansion only after the loss of a constant share of the edges at every node. The rest of the list is replaced by new samples.
4. The graph made of new samples is a good expander with high chance, because each of its edges is a near-uniform choice. This needs a bound for a sum of dependent draws, but each draw is near-uniform given the past, and martingale bounds do this.
5. A **new node** gets its first entries from the list of its contact, not from a walk, because a walk takes R · Δ ticks and T is a constant. Many new nodes can copy the same list. This does not break the degrees, because a node that has a full list does not accept more links; and it does not break (U), because the list that is copied is already near-uniform.

**What is hard in this plan.** Steps 3 and 4: showing that the graph stays an expander for ever, not only after the start, when the environment decides who joins, through whom, and who leaves. **I have not done this.** The start is simple: n₀ nodes are all linked with each other.

**What is known elsewhere** (I know the titles, not the details, and I have not checked that the models match ours): keeping a random-like graph of small degree under adversarial churn with random walks (Augustine, Pandurangan, Robinson, Upfal, SODA 2012; Law and Siu, INFOCOM 2003), and random samples of nodes that survive an attacker (Brahms, Bortnikov and others, 2009). Their churn is a share of the whole network per round, not a number near every node. These are the places to look for a proof of step 4.

## 5. The environment sees only the past

In the Lean model the environment now sees only what has happened: at tick t, who is online, who gets a contact, which delays end and which packets arrive depend only on the random bits of the ticks before t (`Environment` in [Model.lean](lean/MeshProtocol/Model.lean)). With an environment that sees the future bits the invariant of section 4 would be false: knowing where every walk ends, it could switch that node off at the right moment.

## Where this stands

| | State |
|---|---|
| A list of random samples is the only design of the three that survives the attacks | Argued above |
| The chance that a join fails, if (U) holds and λ · f / (1 − f) < 1 | Proved on paper, section 3 |
| (U): the new entries are near-uniform whatever the environment has done | **Reduced to the invariant (G) and a plan. Not proved. The theorem depends on it** |
| The environment sees only the past | Done in Lean |

**f < 1/2 is the limit of this design,** not of the problem: for larger f the new node has to get entries from nodes two hops away, and nothing has been calculated about it.

**What follows if (G) cannot be proved.** Then the theorem is false for every algorithm of this kind, and the assumption has to be changed. The candidates are: bound how much the forbidden sets of different nodes agree; give the environment a smaller power over who is online; or go back to a fixed number of forbidden peers.
