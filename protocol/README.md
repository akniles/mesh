# Mesh Protocol: definitions and requirements

Mesh Protocol keeps a changing network in one piece and delivers data in it. There is no centre: every node knows only a small part of the network and follows the same rules.

This document defines the problem, not the solution. It says what the network is, what can happen to it, and what a correct protocol must guarantee. It is written so that it can later be translated into [Lean](https://lean-lang.org) and the guarantees can be proved.

> Draft. It is not known yet whether one algorithm can meet all the requirements. See [What is known](#what-is-known).

## 1. The network

**Time** is a sequence of ticks: t = 0, 1, 2, … A statement about "an interval" is about every tick in it.

**Node.** Every node has an identifier that never changes. A node is **online** or **offline**. An offline node does nothing, but keeps its memory.

**Allowed pair.** At every tick, some pairs of online nodes are allowed to be linked. The environment decides which, for whatever reason. A pair has no direction.

**Link.** An allowed pair that uses this possibility. Data moves only along links.

**The graph G(t).** Its vertices are the nodes online at t. Its edges are the links at t.

**Component.** A connected component of G(t).

**Together.** Two nodes are together during an interval if both are online and in one component at every tick of it. The path between them may change all the time.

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

**Delay.** Nothing is immediate. A message arrives, and a link opens, after at least 1 and at most **Δ** ticks. The environment chooses the delay each time. If the link breaks on the way, the message may be lost.

**Nobody reports a loss.** When a neighbour goes offline or a link breaks, the node is not told. It can only notice that nothing arrives any more.

**A protocol** is one function, the same for all nodes: from the memory and the arrived events to the new memory and the actions. **An execution** is everything that happened in one possible history of the network: the choices of the environment and the answers of the protocol.

## 3. What we assume about the environment

No protocol can help if everything breaks at once. The guarantees hold for every execution in which the following is true. The environment may do the worst that these rules permit.

A **change** is one of four events: a node goes offline, a node comes online, a link breaks, a contact is made. The first and the third are **losses**. A change is **near** node v if it happens to v, to a neighbour of v or to a link of v, or if it is a contact between v and another node. For a node that comes online, its neighbours are those it had when it left.

| | Assumption |
|---|---|
| **A1. Changes are limited** | In any T ticks there are at most **k** changes near any one node |
| **A2. Most pairs are allowed** | At any tick, a node is not allowed to be linked with at most k nodes of its component |
| **A3. The component is not too small** | It has at least **n₀** nodes |
| **A4. Nodes are honest** | Every node follows the protocol. Clocks run at the same speed |
| **A5. The load is limited** | Applications send at most a given amount of data from one node and to one node in T ticks, and the lifetime of the data is limited |

**Why "near any one node" and not "in the whole network".** If k counted all losses, it would have to grow with the network. Suppose there are a billion nodes, 1% of them leave every hour, and T is a minute. Then k is about 170 thousand. A node with k links can lose all of them, so every node would need more than 170 thousand links. When k counts only the losses near one node, the total number of losses has no limit. A1 also assumes less: if at most k are lost in the whole network, then at most k are lost near any node.

## 4. Requirements

A protocol is correct for given k, T and Δ if the following is true in every execution that meets the assumptions.

### Connectivity

**R1. Joining.** If a node gets a contact with an online node, and the pair stays online and allowed for T ticks, then by the end of them the two are together. The same is true when a node comes back online, for the nodes it was linked with when it left.

**R2. Those who were together stay together.** If two nodes have been together for T ticks, they stay together as long as both are online.

*So the number of components never grows because nodes leave. Only a node that joined less than T ago can be cut off.*

**R3. Paths are short.** Between two nodes that have been together for T ticks there is a path of at most L(n) links, where n is the size of the component and L grows as log n.

### Delivery

An **item** is a piece of data of limited size with a sender, a recipient and a lifetime. The sender chooses the lifetime. The protocol does not look inside. An item counts as sent when the protocol has accepted it. While A5 holds, the protocol accepts every item.

**R4. Nothing is invented.** The recipient gets only items that the sender has sent to it, unchanged and each at most once.

**R5. The sender is not deceived.** If the sender is told "delivered", the recipient has the item. If it is told "stored", R7 holds for the item.

**R6. Delivery to a node that is online.** If the sender and the recipient are together for W ticks during the lifetime of the item, the recipient has it and the sender is told "delivered" by the end of them. The sender is told "stored" after at most W ticks together with any n₀ nodes. W depends on T, Δ and L(n).

**R7. Delivery to a node that is offline.** After "stored" the sender is no longer needed: it may go offline forever. The recipient gets the item if before the end of the lifetime it is together for W ticks with an **heir** of the component where the item was stored.

*The heirs are defined step by step. Every node that was together with the sender for the T ticks before "stored" is an heir. A node that is together with an heir for T ticks becomes an heir. A node that goes offline stops being one. So the component can replace all its nodes and still keep the item.*

### Resources

**R8. Every node has limits, and the protocol keeps them.** At every node:

| Resource | How it is measured | Limit |
|---|---|---|
| Links | Number at one tick | d |
| Memory | Bits at one tick, including items stored for others | M |
| Traffic | Bits sent and received in any T ticks | B |
| Computation | Elementary operations in any T ticks | C |

- **The limits do not depend on the size of the network**, except through powers of log n. An identifier alone takes log n bits. So no node can know the whole component.
- **A node can give more than the minimum.** What is above it goes to storing and passing items of others.
- **When there is no space or traffic left, the protocol refuses new items** and says so. It never drops an item that it called "stored" before its lifetime ends.

## 5. Parameters

| | Meaning | Who sets it |
|---|---|---|
| Δ | The longest delay | The environment |
| k | How many changes near one node we survive | We do. A larger k costs more links |
| T | How fast the protocol repairs the graph | We do. At least 2Δ: noticing a loss and opening a new link can each take Δ |
| n₀, d, M, B, C, L, W | The price | They follow from k, T, Δ and the algorithm. The smaller, the better the algorithm |

## What is known

Let us take one moment without time and delays. A set of lost nodes and links is **permitted** if at most k of them are near any one node. A graph is **k-robust** if it stays connected after every permitted loss.

1. **If k ≥ 1, every node of a k-robust graph with at least two nodes has at least k + 1 links.** Otherwise the node can lose all of them.
2. **A k-robust graph with n ≥ 2 nodes exists only if n ≥ 2k + 1.** With n ≤ 2k even the graph with all links can be cut into two halves, and every node loses at most k links. So n₀ ≥ 2k + 1.
3. **Beginning with 2k + 1 nodes such graphs exist, and the number of links per node depends only on k.** Divide the nodes into groups of at least 2k + 1. Arrange the groups as a tree in which every group has at most three neighbours. Link every node with its whole group and with all nodes of the neighbouring groups. A permitted loss cannot remove a whole group. Two remaining nodes of one group still have a link or a common neighbour. A remaining node still has a neighbour in the next group. So the graph stays connected, however many nodes were lost in total. In a balanced tree the paths also grow only as log n, as R3 demands.

A program has also tried all permitted losses in small graphs with k = 1 and k = 2: all sizes up to 2k + 2 for statement 2, and short chains of groups for statement 3.

**What is not known:** an algorithm that keeps such a graph when nodes see only their neighbours, messages are late and the losses continue. This is the next step. The groups above show only that the goal itself is possible. They do not have to be the solution.

## What this version leaves out

1. **Pairs that are often forbidden.** A2 is the strongest simplification here. In a real network many pairs may be forbidden for a long time. After the first proof A2 should be the first to be weakened.
2. **Hostile nodes, and keeping the content secret.** Without A4 every requirement has to be stated again, for honest nodes only.
3. **Hiding who talks to whom.**
4. **Order of items.** An application can number them itself.
5. **One sender and very many recipients.**
6. **Small and sparse networks.** If a component has fewer than n₀ nodes, R2 is promised only while there are no losses, and R3 and R7 are not promised. A node that goes offline in one component and comes online in another may carry items with it, but we promise nothing about this either.
7. **How often the assumptions fail.** In a real network losses are random, and sometimes more than k happen near one node. Measurements must show how rare this is for a given k and T.
