# Mesh Protocol: can the neighbours be kept mixed?

This note works on one question from the [theorem to prove](README.md#the-theorem-to-prove): the new node v enters through a contact w and has to get k + 1 links with nodes that are allowed to it. Everything is on paper. Nothing here is proved in Lean.

> Draft. One step is proved on paper, one is not. See [Where this stands](#where-this-stands).

## 1. The question

The nodes that w can offer to v are its neighbours: a list of ℓ entries. Up to f percent of all online capable nodes can be forbidden to v. Call them **the forbidden set of v**. The environment knows the algorithm, chooses the contact w and the moment, and is not allowed to look at which pairs we will want to link. It can only pick a w whose list is full of the forbidden set of v.

**What the list must satisfy:** for every new node v and every contact w, the list of w has at least k + 1 entries that are online and allowed to v, except with a chance of at most ε divided by the number of possible (v, w, tick) triples.

## 2. Three designs and what breaks them

**A list taken from the contact.** A new node copies the neighbours of its contact. Then neighbours of neighbours all sit in the region where the first nodes were, and the lists of a region are alike. The environment forbids that region to v and picks a contact inside it. *Breaks.*

**A list by order of identifiers**, for example the nearest identifiers on a ring. When a neighbour leaves, the next identifier takes its place, and it is known in advance who that is. The environment decides who is online, and so it brings exactly the nodes of the forbidden set into the interval around w and switches the others off. Every switch-off near w counts as a change, and at most k are allowed per T ticks, but the attack needs only polylog windows. *Breaks.*

**A list of random samples.** Every entry is an independent random node of the network, and it is replaced by a new random sample when it has lived τ ticks or has died. The environment cannot predict who the replacement will be. This is the design that survives the next section.

## 3. What is proved on paper: one list

**The setting.** Every entry of the list of w is a random node, chosen uniformly among the online capable nodes that are allowed to w. This is the assumption that has not been proved; see section 4. Then:

- The online capable nodes allowed to w are at least 1 − f of the online capable nodes, and the forbidden set of v is at most f of them. So an entry is in the forbidden set of v with chance at most **q = f / (1 − f)**. This needs f < 1/2.
- The environment sees all random bits in advance, and it can make an entry be drawn again by taking its node offline. That is one change near w, so at most k per T ticks, and at most **K = k · τ / T** during the life of the list.
- Every taking offline replaces one entry, so it can turn at most one entry from allowed into forbidden. So the number X of entries in the forbidden set of v is at most X₀ + K, where X₀ counts the entries whose first draw is in the forbidden set. The first draws are independent, so X₀ has the binomial distribution with ℓ draws and chance q.
- Let at most **2k** entries be dead at any moment (the algorithm must notice a dead neighbour within T ticks; this is an assumption on the algorithm, not shown).

**The result.** The join fails only if X > ℓ − (3k + 1), so
the chance of failure is at most P( Bin(ℓ, q) ≥ ℓ − 3k − K ).

**Numbers** (k = 3, failure chance at most 2⁻¹²⁸ per join, computed exactly):

| f | q | ℓ for τ = T | ℓ for τ = 4T | ℓ for τ = 16T |
|---|---|---|---|---|
| 10% | 0.11 | 68 | 84 | 136 |
| 25% | 0.33 | 124 | 148 | 236 |
| 33% | 0.49 | 188 | 224 | 344 |
| 40% | 0.67 | 320 | 380 | 576 |

2⁻¹²⁸ is chosen so that the sum over all nodes, contacts and ticks up to H = 2⁶⁴ stays small even for n = 2³⁰. The list size does not depend on n here: n and H enter only through the required chance. For a fixed ε, ℓ grows as log(n² · H / ε) / log(1 / q), which is O(log n). The list grows fast when f comes near 1/2, because q comes near 1.

## 4. What is not proved: the random sample

The result above holds if every entry is a uniform sample among the nodes allowed to w. A node has no list of the whole network, so it must get such a sample from the network itself. Two things are needed.

1. **A near-uniform sample of the whole network, with the ratio at most λ.** Any node is chosen with chance at most λ / n. Then w asks a sampled node for a link, and the answer "yes" means that the pair is allowed. The accepted sample is uniform among the allowed nodes up to the same λ, and the chance of an entry in the forbidden set of v is at most λ · f / (1 − f), which must be below 1. For λ = 1 this is f < 1/2.
2. **The sample is obtained by a random walk over the lists of the nodes themselves**, one step per hop, about log n hops, so about Δ · log n ticks. The walk is near-uniform only if the graph of lists is a good expander (a random walk mixes in about log n steps) at every tick, while the environment turns nodes on and off, k changes near every node per T ticks, and controls who joins through whom.

So the statement to prove is a loop: **if all lists are random samples, the graph is an expander and the walks give random samples**. A proof needs an invariant that is kept at every tick and shows that the lists are replaced faster than the environment can spoil them.

**What is known elsewhere** (I know the titles, not the details, and I have not checked that the models match ours): there are papers on keeping a random-like network of small degree under adversarial churn with random walks (Augustine, Pandurangan, Robinson, Upfal, SODA 2012), and on random samples of nodes that survive an attacker (Brahms, Bortnikov and others, 2009). Their adversary is different: it does not see the future random bits, and the churn is a share of the whole network per round, not a number near every node. These papers are the place to look for a proof, not a proof for us.

## 5. The environment that sees the random bits in advance

In the Lean model the environment sees all random bits of the whole run. Section 3 is proved for this environment. Section 4 probably is not true for it: knowing which node every walk will end at, it can switch that node off and choose the walks that suit it. Every real environment sees only the past. I suggest to change the model: **the choices of the environment at tick t depend only on the random bits of the ticks before t.** The statement in Lean needs one more field in `Environment`. The result of section 3 stays true, because the argument there did not use that the future bits are hidden.

## Where this stands

| | State |
|---|---|
| A list of random samples is the only design of the three that survives the attacks | Argued above |
| Chance that a join fails, if the entries are uniform samples and f < 1/2 | Proved on paper, section 3 |
| The entries are near-uniform samples under churn | **Not proved. The theorem depends on it** |
| The environment sees only the past | To be put into the model |

**f < 1/2 is the limit of this design,** not of the problem: for larger f the new node has to get entries from nodes two hops away, and nothing has been calculated about it.

**What follows if section 4 turns out to be false.** Then the theorem is false for every algorithm of this kind, and the assumption has to be changed. The candidates are: bound how much the forbidden sets of different nodes agree; give the environment a smaller power over who is online; or go back to a fixed number of forbidden peers.
