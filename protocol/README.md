# Mesh Protocol: definitions and requirements

Mesh Protocol keeps a network connected while nodes come, go and lose links, and joins networks that find each other. No node knows the whole network: each one remembers a small part of it, and this part gets out of date all the time. Nodes learn about changes only from packets, and packets take time.

This document defines the problem. It says what the network is, what can happen to it, and what an algorithm must guarantee. It does not speak about delivery of data: that comes later.

The text is written in Lean in [Model.lean](lean/MeshProtocol/Model.lean): the network in time, the assumptions, the requirements (`Protocol.KeepsNetworks`) and the price (`Price`). These are definitions, not proofs that an algorithm meets them.

> Draft. It is not known yet whether one algorithm can meet all the requirements. See [What is known](#what-is-known).

## 1. The network

**Time** is a sequence of ticks: t = 0, 1, 2, … A statement about "an interval" is about every tick in it.

**Node.** Every node has an identifier that never changes. A node is **online** or **offline**. An offline node does nothing, but keeps its memory.

**Allowed pair.** At every tick, some pairs of online nodes are allowed to be linked. The environment decides which, for whatever reason. A pair has no direction.

**Capable and ordinary nodes.** Every node is either **capable** or **ordinary**, from the start and for ever. A capable node is one that others can reach: how it comes to be so does not matter to the protocol. A node knows its own kind, and learns the kind of others only from packets.

**Link.** An allowed pair that uses this possibility. Packets move only along links.

**The graph G(t).** Its vertices are the nodes online at t. Its edges are the links at t.

**Component.** A connected component of G(t).

**Bond.** Two nodes are **bonded** if the protocol must keep them together. A bond appears in three ways:

- One of two nodes gets a contact with the other, and the pair stays allowed for T ticks. After them the two are bonded.
- A node comes back online, and the pair with a node it was linked with when it left stays allowed for T ticks. After them the two are bonded.
- If at one tick u is bonded with w, and w with v, then u is bonded with v.

A bond ends only when one of the two nodes goes offline. If w leaves, u and v stay bonded.

**The network of a node** is all nodes bonded with it, and the node itself. Below, **n** is the largest number of nodes that any network has had so far. Two networks that get a contact become one.

## 2. Who can do what

**The environment** can at any tick:

- turn a node on or off;
- allow or forbid a pair. If the pair was linked, the link breaks;
- make a **contact**: give a node the identifier of another node. This is how a new node enters the network, and the only way two components can find each other.

**A node** decides only from its own memory and from what has just arrived. At every tick it can:

- send a packet to a neighbour, that is, over one of its links;
- open a link to a node whose identifier it has in memory. This works if the pair is allowed and the other node accepts new links;
- close one of its links, accept or refuse new ones;
- change its memory;
- use random bits: in order to pick a random node from a list, it computes the pick from them. The bits of all nodes and ticks are independent, and each is 0 or 1 with chance one half.

So a node learns an identifier only from a contact or from a packet.

**Delay.** A packet that is sent at tick s arrives at tick s + d, where d is between 1 and Δ. The environment chooses d each time. The same holds for opening a link. If the link stays up for the whole time, the packet must arrive; if it breaks on the way, the packet may be lost. Two equal packets are two packets.

**Nobody reports a loss.** When a neighbour goes offline or a link breaks, the node is not told. It can only notice that nothing arrives any more. But a node knows when it has itself come back online.

**An algorithm** is one function, the same for all nodes: from the memory, the arrived events and the random bits to the new memory and the actions. **An execution** is everything that happened in one possible history of the network: the choices of the environment, the random bits and the answers of the algorithm.

## 3. What we assume about the environment

No algorithm can help if everything breaks at once. The guarantees hold for every execution in which the following is true. The environment may do the worst that these rules permit. It is **oblivious**: everything it chooses is fixed before the run and cannot depend on the random bits. There is one exception: **which pairs are allowed does not depend on the random bits**. Whether two devices can be linked is a fact about the world, and the world does not look at our random bits. The forbidden pairs may be anything else, for example whole classes of nodes that cannot reach each other.

A **change** is one of four events: a node goes offline, a node comes online, a link breaks, a contact is made. The first and the third are **losses**. A change is **near** node v if it happens to v, to a neighbour of v or to a link of v, or if it is a contact between v and another node. For a node that comes online, its neighbours are those it had when it left.

| Assumption | What it says |
|---|---|
| **Few changes near one node** | In any T ticks there are at most **k** changes near any one node |
| **Capable nodes are reachable** | At every tick every online node is forbidden to link with at most **f percent** of the online capable nodes (f < 100). Two ordinary nodes may be forbidden to each other always. The set of nodes is fixed before the run and does not depend on the links that the algorithm opens, or on the random bits |
| **Enough capable nodes** | At least one node in **a** of every network is capable |
| **Fresh groups are small** | Call a node *settled* if it was online without a break for the last T ticks. Call two nodes a *fresh contact* if one was given the identifier of the other during the last T ticks while neither was settled. Nodes joined only by fresh contacts form a group of fewer than n₀ nodes. So a newcomer is at most n₀ hops from a settled node, and the world starts small (at most n₀ nodes meet before anyone is settled) |
| **Small networks can grow** | While a network has fewer than **n₀** nodes, but more than one, none of them goes offline and all pairs in it are allowed. n₀ ≥ 2k + 1 |
| **Two origins** | In any interval [s,t] with t − s < W(n), the nodes of a final bond class that were settled at s and stayed online throughout come from at most two bond classes at s. Here n is the largest class size seen through t. W is a polylogarithmic function selected with the price. This does not track origins after complete turnover. |
| **Nodes are honest** | Every node follows the algorithm. Clocks run at the same speed |

**Why "near any one node" and not "in the whole network".** If k counted all losses, it would have to grow with the network. Suppose there are a billion nodes, 1% of them leave every hour, and T is a minute. Then k is about 170 thousand. A node with k links can lose all of them, so every node would need more than 170 thousand links. When k counts only the losses near one node, the total number of losses has no limit.

**Why this is a limit on capable nodes, and a global one.** In a real network most pairs of nodes cannot be linked, so the assumption speaks only about the pairs that can. Two ordinary nodes never need a link: every node must be able to reach nearly all capable nodes. If the limit were inside the current component, opening a new link would change the component and could break the assumption that the proof stands on. Only the physical possibility is dense: a node still has to learn an identifier and open the link. The fewer capable nodes there are (the larger a is), the more every one of them has to carry.

## 4. Requirements

An algorithm is correct for given k, T and Δ if the following is true for every environment that meets the assumptions. Everything is **sure**, except the first requirement: it holds with a chance.

**Connectivity.** Bonded nodes are in one component at every tick, **with chance at least 1 − ε**. The chance is over the random bits.

*So a node that got a contact joins within T ticks, two networks that got a contact become one, and the number of components never grows because nodes leave. A graph where every node has at least k + 1 links and which is built as described in [What is known](#what-is-known) survives any k losses near each node. The algorithm must rebuild it within T ticks after the losses, with only the knowledge below.*

**Short paths.** Between two nodes that have been bonded for S(n) ticks there is a path of at most L(n) links. S and L grow no faster than a power of log n.

*This requirement was in the previous version and is not in the task as it was set. It is kept because without it the graph may stay connected as a very long chain. Remove it if it is not needed.*

*Why it takes longer than T: imagine n new nodes that get contacts in a chain, all at the same tick. In one tick a node can learn only what its neighbours know, so the distance along the chain that one link covers can at most double. After T ticks the ends of the chain are still at least n / 2ᵀ links apart, and for a large n this is more than any power of log n.*

*Why the requirements speak of bonds and not of components: imagine two large networks and a contact between them that lasts only two ticks, while messages take longer. This is too short to tell the neighbours about it. Before the link breaks, two other nodes get such a contact, and so on. The two networks are in one component all the time, but no algorithm has a chance to link them reliably.*

**A small view of the graph.** At every tick a node has in memory identifiers of at most **c · log₂ n** other nodes, and it has links only to them. The number c is a constant that the algorithm chooses. Some of these nodes may already be offline or gone, and nobody tells the node about it.

**A ceiling, not an asymptote.** This holds at **every** tick with a concrete c. The ceiling depends only on n, never on the number of the tick or on how long the network has lived. If n stays the same for a million ticks, the view does not grow. The same is true of every limit below.

**Bounded memory.** At every tick the whole memory of a node, in bits, is at most **M(n)**, which grows no faster than a power of log n. Everything counts: identifiers, counters, timers, packets waiting to be sent. A number takes a fixed number of bits, so a counter of ticks is allowed, because **time is bounded**: the requirements hold up to the tick H, the end of time, a constant of the world (for example 2⁶⁴ ticks). A counter below H takes log₂ H bits. After H nothing is promised. Memory is limited as a whole, so a number cannot be used to hide a graph: all that a node keeps still has to fit into M(n) bits, and it can use only the identifiers that its view holds.

**Few packets.** For every node, and not on average over nodes:

- in one tick it sends and receives at most **P(n)** packets (the **peak**);
- in any T ticks it sends and receives at most **B(n)** packets.

P and B grow no faster than a power of log n. A packet is a packet whatever its size; the size of one packet is limited by a constant of the algorithm, so that bits are limited too. Setup of links and repeated attempts count.

Computation of a node is not limited separately yet: in one tick it is limited through the packets. If this turns out to be too weak, a separate limit will be added.

## 5. Parameters

| | Meaning | Who sets it |
|---|---|---|
| Δ | The longest delay | The environment |
| k | How many changes near one node we survive | We do. A larger k costs more links |
| T | How fast the algorithm repairs the graph | We do. At least 2Δ: noticing a loss and opening a new link can each take Δ |
| n₀ | The size of the start | At least 2k + 1 |
| a, f | How rare capable nodes are, and what percent of them is forbidden to a node | The environment |
| ε | The chance that connectivity fails | We choose it, for example 10⁻⁹. A smaller ε costs a larger c |
| H | The end of time | A constant of the world |
| c, M, P, B, S, L | The price | They follow from n, k, T, Δ and the algorithm. The smaller, the better |

## The theorem to prove

**The set of identifiers is finite** (for example all 256-bit strings), and **the price does not depend on it.** Both are conditions of the theorem, found while writing the algorithm. Memory is counted in bits, so an identifier costs the number of bits of the set it comes from; if identifiers could be any natural number, the environment would choose ones longer than any bound. So memory and packets are counted in *words* wide enough for an identifier and for a counter of ticks, and the set of identifiers is finite. But if the price could depend on the set of identifiers, the algorithm "keep every identifier you hear of" would have a constant view and the theorem would be about nothing (I made this mistake in an earlier version). So the price is chosen first, and then for every finite set of identifiers there is an algorithm. It follows that a node must adapt its list to the size of the network: it needs an estimate of ln N, which is why that step cannot be skipped.

Written in Lean as `Solvable` in [Model.lean](lean/MeshProtocol/Model.lean):

> For all k, a, f < 100 and ε > 0 there are m and n₀ such that for every delay Δ and every end of time H there is an algorithm and a price, so that for every environment that meets the assumptions with T = m · Δ: the limits of every node hold always, and connectivity fails with chance at most ε.

The speed of repair (m) and the start (n₀) do not depend on Δ or on the size of the network: otherwise the algorithm could choose a very slow environment for itself. Identifiers are ordered, so that nodes can break symmetry.

**Obstruction to the current target.** `MeshProtocol/Cut.lean` proves that every execution realizing `Cut.Schedule` satisfies all six assumptions yet fails `KeepsBonds` for k=5, a=1, f=60, n₀=n+1 (take n≥10), any T and any W. At tick 1 two chains of n new nodes are introduced. Each side is a clique of allowed pairs. At 1+T a cross contact joins the chains after another T ticks. At 2+2T the entire matching of allowed cross pairs disappears, costing at most one broken link per node. The bond persists. This argument is independent of random bits. Realization of this schedule by an Environment for each protocol is a separate obligation, so this is not yet a Lean proof of `¬ Solvable`. A candidate replacement is a budget on forbidden peers in the relevant local pool, with enough slack for losses; a global percentage can be diluted by unrelated networks.

**Why the algorithm picks at random.** Without random bits and with a percent of forbidden pairs the theorem is false. The argument is on paper and is not in Lean:

1. An environment that knows the algorithm takes a large network and a new node v with one contact w.
2. In T ticks v can learn only about polylog(n) identifiers: a packet is small and the number of packets is limited.
3. That is a tiny part of f percent of the capable nodes, so the environment may forbid exactly these pairs. v stays linked only with w.
4. Then w goes offline. This is one change near v, allowed if k ≥ 1. Now v is alone, but still bonded with the network.

With random bits this does not work: the forbidden pairs are fixed before them, so v picks candidates that the environment cannot foresee. A fixed number q of forbidden peers instead of a percent would also work without random bits; it is kept in Lean as `FewCapablePairsForbidden` and `Admissible` does not use it.

**The chance of failure, on paper.** A new node picks m candidates at random among the neighbours of its contact. Each is forbidden to it with chance at most f percent, and it needs k + 1 allowed ones. For f = 50%, k = 3, m = 64 the chance of failing is about 2.4 · 10⁻¹⁵ per joining. For the whole life of the network one adds the chances over all nodes, contacts and ticks up to H, so m must grow as log(n² · H / ε) / log(1 / f). That is O(log n) with a constant that contains log H and log(1 / ε), so it fits into the small view.

**Open, and the likely place of a mistake.** The estimate above assumes that every pick is forbidden to the new node v with chance about f percent, independently of the other picks. That is true only if the neighbours of the contact w look like a random sample of the whole network. They need not. The algorithm links w with nodes it has learned about from its own neighbours, so the neighbours of w may all sit in one region of the network. The environment can then choose a contact w whose neighbours are exactly the nodes forbidden to v (up to f percent of the network can be forbidden to v). Then all the picks of v fail together, v stays linked only with w, and the argument of the previous section works again.

So the theorem is true only if the algorithm keeps the neighbours of every node well mixed: the set of neighbours of any node must contain about the same share of any fixed set of nodes as the whole network does, whatever the environment chooses to do (who joins through whom, who leaves). Nobody has shown that such an algorithm exists. If it does not, the theorem is false and the assumptions must change.

The work on this question is in [MIXING.md](MIXING.md). On paper: one list of random samples fails a join with a chance that is computed and small, if f < 1/2. Not proved: that the lists stay random samples while the environment turns nodes on and off. [SAMPLING.md](SAMPLING.md) contains a proof for an oblivious environment. It also contains a finding: **with k ≥ 3 and Δ ≥ 2 no algorithm works if the environment can grow a chain of new nodes, each the contact of the next, faster than news travels.** The theorem needs an assumption that limits such chains. It is accepted: see "Fresh groups are small" in the assumptions table.

## What is known

Let us take one moment without time and delays. A set of lost nodes and links is **permitted** if at most k of them are near any one node. A graph is **k-robust** if it stays connected after every permitted loss.

1. **If k ≥ 1, every node of a k-robust graph with at least two nodes has at least k + 1 links.** Otherwise the node can lose all of them.
2. **A k-robust graph with n ≥ 2 nodes exists only if n ≥ 2k + 1.** With n ≤ 2k even the graph with all links can be cut into two halves, and every node loses at most k links. So the start must have at least 2k + 1 nodes.
3. **Beginning with 2k + 1 nodes such graphs exist, and the number of links per node depends only on k.** Divide the nodes into groups, and choose a **core** of at least 2k + 1 nodes in every group. Link every node with the core of its group, and the core with the cores of the neighbouring groups. A permitted loss cannot remove a whole core, so the graph stays connected, however many nodes were lost in total. If everybody is in the core and the groups form a tree, a node has at most 16k + 4 links.

**These three statements are proved in Lean,** without `sorry` and with the standard axioms only. The definitions are in [Graph.lean](lean/MeshProtocol/Graph.lean), statements 1 and 2 in [Limits.lean](lean/MeshProtocol/Limits.lean), statement 3 in [Groups.lean](lean/MeshProtocol/Groups.lean). To check them, install Lean and run `lake build` in the directory `lean`. The first run downloads [Mathlib](https://github.com/leanprover-community/mathlib4), about 8 GB. The length of the paths is not proved in Lean yet.

4. **Groups can be kept almost equal.** Arrange the groups as a cube with D dimensions. In every round each group shares its nodes equally with one neighbour. If a group loses at most a nodes and gets at most b new ones in a round, then after D rounds two groups never differ by more than D(a + b + 1) nodes. It does not matter where the nodes leave and where they come. Proved in Lean: [Balance.lean](lean/MeshProtocol/Balance.lean).

**An example.** [Example.lean](lean/MeshProtocol/Example.lean) is an execution with two nodes that wake up, a contact, a link that opens after a delay, and a protocol that reacts to the contact. It satisfies every rule of `Execution`, so the rules do not contradict each other. It is proved in Lean. It does not yet check the assumptions or the requirements on an example.

**What is not known:** whether an algorithm exists that meets all the requirements, in particular the small view. The candidate in [ALGORITHM.md](ALGORITHM.md) is the closest: on paper a node has O(k · log n) acquaintances, which fits the small view, but the constant is large and most of it is not checked.

## What this version leaves out

1. **Delivery of data.** It will use the same network.
2. **Capable nodes that cannot reach each other.** Here capable nodes reach nearly all capable nodes. This is the strongest simplification left, and after the first proof it should be the first to be weakened.
3. **Hostile nodes.**
4. **How often the assumptions fail.** In a real network losses are random, and sometimes more than k happen near one node. Measurements must show how rare this is for a given k and T.

## When the algorithm is ready

1. **The problem is fixed.** The model, the assumptions and the requirements are written in Lean, and a person has read and accepted them. Lean checks proofs. It cannot check that we prove the right thing.
2. **The algorithm is one function:** from the memory and the arrived events to the new memory and the actions. Code can be written from it without guessing anything.
3. **The requirements are proved** for every size of the network and every k, without `sorry` and without axioms of our own.
4. **The proof is not empty.** Exhibit an execution that meets the assumptions, in which a node joins, two networks merge, a node leaves and a link fails.
5. **The price is written as formulas:** c, M, P, B, S, L and T as functions of k, Δ and n.
6. **The price is acceptable.** With real numbers, for example a billion nodes, it fits into the budget of a weak device. The budget itself is not chosen yet.
7. **The assumptions are compared with reality.** A simulation with random losses shows how often more than k happen near one node, and what happens to the network then.

If a requirement turns out to be impossible, the result is a proof of that and a corrected requirement.

| Stage | What is proved | State |
|---|---|---|
| **Graphs exist** | Graphs that survive every permitted loss exist | Done |
| **Maintaining connectivity** | The requirements of this document | The text is being agreed. The algorithm is not ready |
| **Fewer allowed pairs** | The same when capable nodes cannot reach each other either, with a weaker "capable nodes are reachable". Only after this can the algorithm work in the real internet | |
| **Hostile nodes** | The same with hostile nodes | |

Every idea for the maintenance of connectivity has to be tested early against the stage with fewer allowed pairs. Code of the SDK, formats of packets and encryption are not part of the protocol.
