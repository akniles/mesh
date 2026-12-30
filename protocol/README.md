# Mesh Protocol: definitions and requirements

Mesh Protocol maintains connected components as nodes join, leave and lose links. Messages in this model are control messages used to maintain the graph.

This document defines the problem. It says what the network is, what can happen to it, and what a correct protocol must guarantee. The solution we are working on is in [ALGORITHM.md](ALGORITHM.md). Both are being translated into [Lean](https://lean-lang.org), where the guarantees can be proved.

[Model.lean](lean/MeshProtocol/Model.lean) defines the network in time, A1–A3, R1–R3 (`Protocol.KeepsNetworks`) and a separate cost claim (`Protocol.CostBound`). These are specifications, not proofs that the algorithm meets them. The protocol uses only control messages.

> Draft. It is not known yet whether one algorithm can meet all the requirements. See [What is known](#what-is-known).

## 1. The network

**Time** is a sequence of ticks: t = 0, 1, 2, … A statement about "an interval" is about every tick in it.

**Node.** Every node has an identifier that never changes. A node is **online** or **offline**. An offline node does nothing, but keeps its memory.

**Allowed pair.** At every tick, some pairs of online nodes are allowed to be linked. The environment decides which, for whatever reason. A pair has no direction.

**Link.** An allowed pair that uses this possibility. Data moves only along links.

**The graph G(t).** Its vertices are the nodes online at t. Its edges are the links at t.

**Component.** A connected component of G(t).

**Bond.** Two nodes are **bonded** if the protocol must keep them together. A bond appears in three ways:

- One of two nodes gets a contact with the other, and the pair stays allowed for T ticks. After them the two are bonded.
- A node comes back online, and the pair with a node it was linked with when it left stays allowed for T ticks. After them the two are bonded.
- If at one tick u is bonded with w, and w with v, then u is bonded with v.

A bond ends only when one of the two nodes goes offline. If w leaves, u and v stay bonded.

**The network of a node** is all nodes bonded with it, and the node itself. Below, **n** is the largest number of nodes that any network has had so far.

## 2. Who can do what

**The environment** can at any tick:

- turn a node on or off;
- allow or forbid a pair. If the pair was linked, the link breaks;
- make a **contact**: give a node the identifier of another node. This is how a new node enters the network, and the only way two components can find each other.

**A node** decides only from its own memory and from what has just arrived. At every tick it can:

- send a message to a neighbour, that is, over one of its links;
- open a link to a node whose identifier it has in memory. This works if the pair is allowed and the other node accepts new links;
- close one of its links, accept or refuse new ones;
- change its memory.

So a node learns an identifier only from a contact or from a message.

**Delay.** An attempt at tick s completes at the start of tick s+d, 1 ≤ d ≤ Δ. A successful link is usable at that tick, without an extra tick. Each send occurrence gives rise to at most one receive occurrence and each receive has a distinct matching send, even for equal messages. A send on a link that stays up for the full delay must arrive; interruption permits loss. Each wake, contact or transition to linked is reported once to each intended observer. Repeated attempts count separately.

**Nobody reports a loss.** When a neighbour goes offline or a link breaks, the node is not told. It can only notice that nothing arrives any more. But a node knows when it has itself come back online.

**A protocol** is one function, the same for all nodes: from the memory and the arrived events to the new memory and the actions. **An execution** is everything that happened in one possible history of the network: the choices of the environment and the answers of the protocol.

## 3. What we assume about the environment

No protocol can help if everything breaks at once. The guarantees hold for every execution in which the following is true. The environment may do the worst that these rules permit.

A **change** is one of four events: a node goes offline, a node comes online, a link breaks, a contact is made. The first and the third are **losses**. A change is **near** node v if it happens to v, to a neighbour of v or to a link of v, or if it is a contact between v and another node. For a node that comes online, its neighbours are those it had when it left.

| | Assumption |
|---|---|
| **A1. Changes are limited** | In any T ticks there are at most **k** changes near any one node |
| **A2. Most pairs are allowed (dense baseline)** | At each tick every online node has at most k forbidden peers among all other online nodes in the deployment. Deployment membership is fixed before the run, independently of the links opened by the protocol |
| **A3. Small networks can grow** | While a network has fewer than **n₀** nodes, but more than one, none of them goes offline and all pairs in it are allowed |
| **A4. Nodes are honest** | Every node follows the protocol. Clocks run at the same speed |

A2 is deliberately stronger than a bound within each current component. Otherwise, opening a bridge could invalidate the premise of the theorem. Only physical opportunities are dense: nodes still have to learn identifiers and open links. A1 still refers to actual neighbours; a proof must cover the response to each admissible schedule of changes, not merely exhibit one quiet execution.

**Why "near any one node" and not "in the whole network".** If k counted all losses, it would have to grow with the network. Suppose there are a billion nodes, 1% of them leave every hour, and T is a minute. Then k is about 170 thousand. A node with k links can lose all of them, so every node would need more than 170 thousand links. When k counts only the losses near one node, the total number of losses has no limit. A1 also assumes less: if at most k are lost in the whole network, then at most k are lost near any node.

## 4. Requirements

A protocol is correct for given k, T and Δ if the following is true in every execution that meets the assumptions.

### Connectivity

**R1. Joining, and R2. Staying together.** At every tick, bonded nodes are in one component.

*So a node that got a contact joins within T ticks, and the number of components never grows because nodes leave.*

**R3. Paths are short.** Between two nodes that have been bonded for S(n) ticks there is a path of at most L(n) links. S and L grow as a power of log n.

*Why it takes longer than T: imagine n new nodes that get contacts in a chain, all at the same tick. In one tick a node can learn only what its neighbours know, so the distance along the chain that one link covers can at most double. After T ticks the ends of the chain are still at least n / 2ᵀ links apart, and for a large n this is more than any power of log n. No protocol can do better.*

*Why the requirements speak of bonds and not of components: imagine two large networks and a contact between them that lasts only two ticks, while messages take longer. This is too short to tell the neighbours about it. Before the link breaks, two other nodes get such a contact, and so on. The two networks are in one component all the time, but no protocol has a chance to link them reliably.*

### Cost per device

The model charges two tag bits and one peer identifier per outgoing action and per incoming link notification or control frame, plus the encoded message. A fixed implementation meter supplies other wire costs, buffer occupancy and operation counts. Its accuracy needs separate justification.

Evaluate cost separately from connectivity. Bound each quantity for every device and report the worst device, not just the mean.

| Resource | How it is measured | Limit |
|---|---|---|
| Links | Number at one tick | d |
| Memory | Peak bits of local state, including identifiers and pending operations | M |
| Traffic | Control bits sent and received in any T consecutive ticks, including setup and retries | B |
| Computation | Elementary operations in any T consecutive ticks, including failed attempts | C |

Estimate d, M, B and C as functions of network size n, local change bound k, window T, delay bound Δ and identifier width. State which parameters are held fixed when n grows. Polylogarithmic cost is a comparison target, not a condition for connectivity.
## 5. Parameters

| | Meaning | Who sets it |
|---|---|---|
| Δ | The longest delay | The environment |
| k | How many changes near one node we survive | We do. A larger k costs more links |
| T | How fast the protocol repairs the graph | We do. At least 2Δ: noticing a loss and opening a new link can each take Δ |
| n₀, d, M, B, C, S, L | The price | They follow from n, identifier width, k, T, Δ and the algorithm. The smaller, the better the algorithm |

## What is known

Let us take one moment without time and delays. A set of lost nodes and links is **permitted** if at most k of them are near any one node. A graph is **k-robust** if it stays connected after every permitted loss.

1. **If k ≥ 1, every node of a k-robust graph with at least two nodes has at least k + 1 links.** Otherwise the node can lose all of them.
2. **A k-robust graph with n ≥ 2 nodes exists only if n ≥ 2k + 1.** With n ≤ 2k even the graph with all links can be cut into two halves, and every node loses at most k links. So n₀ ≥ 2k + 1.
3. **Beginning with 2k + 1 nodes such graphs exist, and the number of links per node depends only on k.** Divide the nodes into groups, and choose a **core** of at least 2k + 1 nodes in every group. Link every node with the core of its group, and the core with the cores of the neighbouring groups. A permitted loss cannot remove a whole core. Two remaining nodes of one group still have a link or a common neighbour in the core. A remaining core node still has a neighbour in the next core. So the graph stays connected, however many nodes were lost in total. If everybody is in the core and the groups form a tree, a node has at most 16k + 4 links.

**These three statements are proved in Lean,** without `sorry` and with the standard axioms only. The definitions are in [Graph.lean](lean/MeshProtocol/Graph.lean), statements 1 and 2 in [Limits.lean](lean/MeshProtocol/Limits.lean), statement 3 in [Groups.lean](lean/MeshProtocol/Groups.lean). To check them, install Lean and run `lake build` in the directory `lean`. The first run downloads [Mathlib](https://github.com/leanprover-community/mathlib4), about 8 GB. The length of the paths is not proved in Lean yet.

4. **Groups can be kept almost equal.** Arrange the groups as a cube with D dimensions. In every round each group shares its nodes equally with one neighbour. If a group loses at most a nodes and gets at most b new ones in a round, then after D rounds two groups never differ by more than D(a + b + 1) nodes. It does not matter where the nodes leave and where they come. Proved in Lean: [Balance.lean](lean/MeshProtocol/Balance.lean).

**What is not known:** whether the whole algorithm is correct. [ALGORITHM.md](ALGORITHM.md) says which of its parts are proved and which are only designed.

## What this version leaves out

1. **Pairs that are often forbidden.** A2 is the strongest simplification here. In a real network many pairs may be forbidden for a long time. After the first proof A2 should be the first to be weakened.
2. **Hostile nodes.** We assume A4.
3. **Small networks under losses.** See A3.
4. **How often the assumptions fail.** In a real network losses are random, and sometimes more than k happen near one node. Measurements must show how rare this is for a given k and T.

## When the protocol is ready

1. **The problem is fixed.** The model, the assumptions A1–A4 and the requirements R1–R3 are written in Lean, and a person has read and accepted them. Lean checks proofs. It cannot check that we prove the right thing.
2. **The algorithm is one function:** from the memory and the arrived events to the new memory and the actions. Code can be written from it without guessing anything.
3. **R1–R3 are proved** for every size of the network and every k, without `sorry` and without axioms of our own.
4. **The proof is not empty.** Exhibit an admissible run with a merge, a departure and a link failure.
5. **Cost estimates** state per-device bounds and their dependence on the parameters above.
6. **The price is acceptable.** With real numbers, for example a billion nodes, it fits into the budget of a weak device. The budget itself is not chosen yet.
7. **The assumptions are compared with reality.** A simulation with random losses shows how often more than k happen near one node, and what happens to the network then.

If a requirement turns out to be impossible, the result is a proof of that and a corrected requirement.

| Stage | What is proved | State |
|---|---|---|
| **M1** | Graphs that survive every permitted loss exist | Done |
| **M2** | Connectivity: R1–R3 and per-device cost analysis | Specification in Lean; algorithm partially proved |
| **M4** | The same when many pairs are forbidden, with a weaker A2. Only after this can the protocol work in the real internet | |
| **M5** | The same with hostile nodes | |

Test candidate algorithms against weaker availability assumptions early.
