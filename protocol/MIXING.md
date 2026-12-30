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

## 5. What the literature says

I looked at the sources below on the web. For the first one I read the abstract and a summary of the full text that a tool produced, not the paper itself; for the others only abstracts and search summaries. So treat the details as to be checked.

- **Cruciani, "Maintaining a Bounded Degree Expander in Dynamic Peer-to-Peer Networks", DISC 2025** ([arXiv 2506.17757](https://arxiv.org/abs/2506.17757)). Synchronous rounds, a network of stable size n. **The adversary is oblivious**: it knows the system but cannot see the random choices of the protocol, and it decides who joins and leaves. Churn is O(n / log^k n) nodes per round. The protocol keeps a **constant** degree: every round each node, with a small chance, drops all its neighbours and draws new ones, nodes with too low a degree draw new ones, nodes with too high a degree drop some. Result: for n^c rounds, with high chance, every snapshot contains an expander on n − o(n) nodes. Two things matter for us. First, **the nodes draw new neighbours uniformly from the whole network: this is assumed, not built.** The paper says it is unrealistic. This is exactly our (U). Second, **a lower bound**: without the periodic refresh of edges an adversary can keep all degrees in range and still destroy expansion. So refreshing (our τ) is needed, not a luxury.
- **Augustine, Pandurangan, Robinson, Upfal, SODA 2012** and **Augustine, Pandurangan, Robinson, Roche, Upfal, FOCS 2015** (see [arXiv 1108.0809](https://arxiv.org/abs/1108.0809)). In the second one the nodes get near-uniform samples themselves, by sending walkers (small messages) that walk Θ(log n) steps; a walker that has walked long enough is a sample. This closes the circle of section 4 for an **oblivious adversary**, with churn O(n / polylog n) per round and a bootstrap phase of O(log n) rounds without churn. This is the closest template for our proof.
- **Brahms, Bortnikov, Gurevich, Keidar, Kliot, Shraer, PODC 2008** ([page](https://dl.acm.org/doi/10.1145/1400751.1400772)). Every node keeps a small view and a list of samples; the samples converge to independent uniform ones, even when a linear share of nodes is Byzantine. It uses min-wise independent permutations and a gossip with attack resistance. It is the template for the stage with hostile nodes, not for this one.
- **Becchetti, Clementi, Natale, Pasquale, Trevisan, SODA 2020**, the source of the RAES protocol, is cited by Cruciani. I did not look at it.

**What differs from our model, and what it means:**

1. **Their adversary is oblivious; ours sees the past.** At this stage nobody is hostile, so oblivious is the realistic choice: devices do not leave because of the random choices of our protocol. An adversary that watches the walkers is the stage with hostile nodes. See section 6.
2. **Their churn is a share of the whole network. Ours is local: at most k changes near any node in T ticks.** The local rule gives the global one. If the graph of links has edge expansion α (every set S of at most half of the nodes has at least α · ℓ · |S| links to the rest), then the set S of nodes that go offline in one window of T ticks has at most k · n / (α · ℓ) nodes: every online node has at most k neighbours in S, so the number of links from S to the rest is at most k · n. For ℓ = c · log n this is n / (α · c · log n) per window, which is in the class of their churn. The local rule is stronger than the global one in one more way: no node can lose many neighbours at once.
3. **They keep a constant degree and get an expander on n − o(n) nodes. We keep a degree of c · log n.** A random graph of this degree is connected, and expands on **all** its nodes, with high chance. So the part "n − o(n)" of their theorem is not needed for us.
4. **They are synchronous, we have delays up to Δ. They sample from the whole network, we must build samples.** The delays turn the rounds of their analysis into windows of Δ ticks, and the walks of length R take R · Δ ticks. This changes the numbers, not the idea, but it has to be redone.
5. **We have forbidden pairs.** A walk goes only over links, and links exist only for allowed pairs. A step of a walk is a random neighbour, so the sample of w is a node that is allowed to the last node of the walk, and w keeps it only if the pair (w, sample) is allowed too. For f < 1/2 the graph of allowed pairs is dense (two nodes have a common allowed neighbour), so it expands, and the walk on the random subgraph expands as well. This is the point where f < 1/2 comes from.
6. **A new node has not got a sample at once.** A joining node takes the list of its contact. In the literature a new node connects to at least one node and then draws samples; the first rounds are bad for it, and the adversary cannot use this because it is oblivious. We need all bonded nodes at every tick, and T is a constant, so the node must be useful at once. This is the place where the protocol differs most from the papers.

## 6. The environment: oblivious or sees the past

**In Lean today** the environment sees only the past: what happens at tick t (who is online, who gets a contact, which delays end, which packets arrive) depends only on the random bits of the ticks before t (`Environment` in [Model.lean](lean/MeshProtocol/Model.lean)). With an environment that sees the future bits the invariant of section 4 would be false: knowing where every walker ends, it could switch that node off at the right moment.

**What an environment that sees the past can do.** It sees where every walker is, and it can switch off the node that holds it, so that the walker is lost and must be sent again. The local rule does not forbid this: the nodes it switches off are far from each other, and each is near only its own neighbours. So it can drop the walkers of one node w that it does not like, as many as the whole network may lose in a window, which is about k · n / (α · ℓ). The walker is hidden from it only until the moment when the remaining steps are too few to forget the place where it is. Because of this the environment can choose among the last one or two hops, and no more. My estimate on paper: the share of the forbidden set of v in the entries of w can grow from f / (1 − f) to about f / (1 − f)², which is below 1 only for f < 0.38; and a chain of such steps over many generations is stopped only by the number of nodes the environment may switch off. This is an estimate, not a proof.

**An oblivious environment** fixes the schedule of who is online, who gets a contact and how long the delays are before the run, and it does not depend on the random bits at all. This is the model of the papers in section 5, for which proofs exist. It is also the right model for this stage: devices do not switch off because of the random choices of our protocol. An environment that looks at the walkers and reacts is an attacker, and attackers belong to the stage with hostile nodes.

**What I suggest:** make the environment oblivious (everything it chooses is fixed before the random bits, as the allowed pairs already are), and put the environment that sees the past into the stage with hostile nodes. The theorem is then weaker than it is now, but it is a theorem for which a proof can be written from the papers. The cost of the change in Lean is small: the four fields `*_sees_past` of `Environment` become `*_is_fixed`, and the delays become a fixed function of (node, tick, number of the action).

## Where this stands

| | State |
|---|---|
| A list of random samples is the only design of the three that survives the attacks | Argued above |
| The chance that a join fails, if (U) holds and λ · f / (1 − f) < 1 | Proved on paper, section 3 |
| (U) for an **oblivious** environment: new entries are near-uniform | **Not proved, but a template exists** (section 5): Augustine et al. for the walks, Cruciani for the refresh. What has to be redone: delays, forbidden pairs, the local rule, the degree c · log n, the first ticks of a new node |
| (U) for an environment that **sees the past** | **Not proved, and I do not know if it is true.** Estimate: only for f < 0.38 |
| The environment sees only the past | Done in Lean. Proposed: oblivious, and move the other to the stage with hostile nodes |

**f < 1/2 is the limit of this design,** not of the problem: for larger f the new node has to get entries from nodes two hops away, and nothing has been calculated about it.

**What follows if (U) cannot be proved.** Then the theorem is false for every algorithm of this kind, and the assumption has to be changed. The candidates are: bound how much the forbidden sets of different nodes agree; give the environment a smaller power over who is online; or go back to a fixed number of forbidden peers.
