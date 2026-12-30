# Mesh Protocol: the algorithm

This is a candidate algorithm for the [requirements](README.md).

> **The small view.** The [requirements](README.md) allow a node to know c · log₂ n others. In this design a core node knows its group and the cores of D neighbouring groups. The group has O(D · k) nodes, and each core has 5k + 1, so a core node knows O(k · log n) others: this fits, with a large constant (about a thousand for a billion nodes). A reserve node knows 5k + 1. This is an estimate on paper.

> **Random choice.** The requirements now allow the algorithm to use random bits, and connectivity holds with chance 1 − ε. This design is deterministic. Where it chooses who joins a group or who is linked with whom, the choice must become random, so that forbidden pairs cannot be aimed at it. This is not done yet.

> Draft. Only two parts are proved, see [What is proved](#what-is-proved). The rest is a design that may still turn out to be wrong.

## The idea

One node is unreliable, but a group of nodes is not. The environment can take only a few nodes of a group in a short time, and new ones replace them. So **a group works like one computer that never fails**, even if after a day none of its first nodes is left.

These reliable groups are arranged as a **cube**. Three things keep it in order:

1. Neighbouring groups all the time **share** their nodes equally, so no group runs empty.
2. When all groups become too large, every group **splits** in two. When they become too small, groups **fold** together in pairs.
3. When two cubes get a contact, the smaller one **merges** into the larger one.

## 1. A group

**Core and reserve.** A group has a core of c nodes, and all other nodes are its reserve. A core node is linked with the whole group and with the cores of the neighbouring groups. A reserve node is linked only with the core of its own group. When a core node leaves, one from the reserve takes its place.

So a weak device can stay in the reserve with about c links, and strong devices do most of the work.

**Rounds.** The group works in rounds. In every round the core nodes:

1. tell each other who of the group is still there, what came from the neighbouring groups, and who wants to join;
2. repeat to each other what they have heard, k + 1 times, so that all have the same information even if some of them leave in the middle;
3. calculate the next state of the group, each by itself. The information and the rules are the same, so the result is the same too;
4. send the result to the reserve and to the neighbouring groups.

A group begins the next round when all its neighbours have finished this one, so nobody needs a common clock. One round takes about 2(k + 1)Δ ticks.

**The smallest core.** Two core nodes must always have a third one that both can reach. Each of them can miss k nodes because the pair is forbidden and k more because a link has just broken. So c ≥ 4k + 1 nodes must be present at any time, and k more replace those who leave during a round.

## 2. A cube of groups

Every group has an address of D bits. Two groups are neighbours if their addresses differ in one bit. So a group has D neighbours, and one can come from any group to any other in at most D steps. There is no centre, and the groups are all equal.

**Sharing.** In round r all groups share their nodes with the neighbour in one dimension. The dimensions take turns: 1, 2, …, D, 1, 2, … If one group has 100 nodes and the other 60, then 20 nodes move, and both have 80. A node first opens its new links, and only then closes the old ones.

This is enough against the worst environment. Suppose that nodes leave only in one half of the cube, and new ones come only in the other half. After D rounds two groups still differ by at most D(a + b + 1) nodes, where a and b are the largest loss and the largest gain of one group in one round.

**Splitting and folding.** While the groups share nodes, they also find out how small the smallest group is. This takes D rounds, and then all groups know it and decide the same.

- If even the smallest group is large, every group splits. Its address gets one more bit, 0 for one half and 1 for the other.
- If the smallest group is too small, every two groups that differ only in the last bit become one.

## 3. New nodes and contacts

**A contact between two groups** becomes a **bridge**: the cores of the two groups link with each other completely. This takes a few rounds, and T must be at least that long. After it no permitted loss can destroy the bridge. A bridge belongs to the groups and not to the two nodes that had the contact, so these may leave.

**One new node** goes to the reserve of the group it has a contact with. A group takes at most one new node per round this way, and the others wait, linked with the core. If enough nodes wait to make a group, they become a cube of their own with D = 0 and a bridge.

**Many new nodes that have contacts only with each other** must divide themselves into groups within T. Every node looks at its near neighbours, and they choose in several steps who begins a group and who joins it. The known method for this needs a number of steps that practically does not grow: 5 are enough for any identifier that fits into a computer.

## 4. Merging two cubes

Let cube X have a bridge to a larger cube Y, from the group with the address x to the group with the address y. Then every group of X gets a partner in Y by one simple rule: **the group x ⊕ v goes to the group y ⊕ v.** The rule keeps neighbours: if two groups were neighbours in X, their partners are neighbours in Y. So the partners are found one step at a time through the cube, in at most D steps.

1. Every group of X makes a bridge to its partner.
2. When all neighbours of a group have done this too, it closes the links inside X.
3. The nodes of the group join the partner.
4. Sharing spreads the new nodes over Y, and Y splits if needed.

**Many cubes at once.** If every cube simply merged into its neighbour, a long chain of cubes could pour into one group. So only two cubes merge at a time, and the work goes in stages:

1. Every cube finds its oldest bridge. All its groups know it after D rounds. The oldest bridges never form a cycle, because the ages along a cycle would have to go down all the time.
2. The cubes connected by these bridges divide into small clusters: one cube in the middle and others around it. They use the same method as new nodes do.
3. The cubes around one middle first merge with each other in pairs, and at the end the result merges with the middle. So a group never gets more than one other group at a time, and its size at most doubles before sharing evens it out.

In every stage at least a fixed part of the old cubes disappears, so about log n stages are enough. A stage takes up to about log² n rounds. So S(n) is about log³ n rounds in the worst case, when a huge number of cubes meet at the same time. When only two cubes meet, about 2D rounds are enough.

New bridges cannot delay the old ones, because the oldest go first. There is no common clock, so the age of a bridge is a number that both cubes count together. This is one of the places where a mistake is likely.

## The price

These are estimates on paper for the worst environment, with b = 1 and without merging. All sizes are in nodes.

| | Formula | k = 3, a billion nodes |
|---|---|---|
| Core c | 5k + 1 | 16 |
| Fold when the smallest group has less than | F = c + 2Dk | 148 |
| Split when the smallest group has at least | 2F + Dk + 1 | 363 |
| Largest possible group | 2F + Dk + 1 + 2D(k + 2) + 2D | 627 |
| Dimensions D | log₂(n / group) | about 22 |
| Links of a core node | group + D · c | up to about 1000 |
| Links of a reserve node | c | 16 |
| Longest path | about D + 4 | about 26 |

**What this means.** The links of a core node grow only as log n, but a thousand is too many for a phone. A phone should be in the reserve. In a group of 300 nodes, 1 node of 19 is in the core. This number should go down: most of the size of a group is a stock for the worst environment.

## Capable and ordinary nodes

The requirements say that many pairs of nodes cannot be linked: only capable nodes must be reachable. The core and the reserve are made for this. **Two reserve nodes never need a link with each other.** Cores consist of capable nodes only.

The groups must then share two kinds of nodes separately: capable ones and ordinary ones. Every group needs at least F of the first kind. The fewer capable nodes there are in the network, the larger the groups and the more links in the core. With one capable node of twenty, a group has about 3000 nodes. This is only an estimate, but it shows that the idea does not break at once.

## What is proved

| Part | State |
|---|---|
| Cores, reserves and links between neighbouring cores survive every permitted loss at one moment | Proved: [Groups.lean](lean/MeshProtocol/Groups.lean) |
| Sharing keeps the groups almost equal, wherever nodes leave and come | Proved: [Balance.lean](lean/MeshProtocol/Balance.lean) |
| No group ever becomes too small, with splitting and folding | Designed |
| All core nodes calculate the same state, with delays, losses and broken links | Designed |
| Many new nodes divide into groups within T | Designed |
| Merging, when new contacts and losses continue all the time | Designed. **The riskiest part** |

**The next steps** are in this order, so that a mistake is found early:

1. Merging: many cubes at once, with new bridges appearing all the time. If it fails, the arrangement of the groups must change.
2. Splitting and folding: the limits F and 2F + Dk + 1.
3. The group as one reliable computer.
4. The complete algorithm as one function, and the proof for the model with time.
