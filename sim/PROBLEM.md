# Problem statement

This is the task every protocol in this repository is judged against. It
describes a network with no servers, where addresses keep changing, and asks
for an algorithm that still delivers messages between friends.

The model keeps only the essence of the real internet. It is meant to be
realistic enough that an algorithm that works here also works on real phones.

## The network

**Time and nodes.** There are N nodes. Time is continuous. Every packet takes
exactly L seconds to arrive. Packets are not lost.

**Online and offline.** At every moment a node is either online or offline.

**Node classes.** Each node belongs to one of three classes. The classes are
an abstraction of NAT.

| Class | Real-world meaning | Who can send to it |
|---|---|---|
| Open | Public IP, no NAT (a server, a home PC with a public address) | Anyone who knows its address |
| Cone | NAT that uses one public address for all destinations | Only nodes it has sent a packet to in the last H seconds |
| Symmetric | NAT that uses a new public address for every destination | Only nodes it has sent a packet to in the last H seconds, and only on the address it used for that node |

**Addresses.** An online node has a public address.

- An open node or a cone node has one address, a_v(t).
- A symmetric node shows a different address to every destination it sends
  to. Its address is useful only to the node it was shown to.

**Delivering a packet.** Node u sends a packet to address x at time t. The
packet arrives at time t + L if all of the following hold:

1. at time t + L, the address x belongs to some node v;
2. v is online at time t + L;
3. one of these is true:
   - v is open;
   - v is closed (cone or symmetric), and some time in [t + L − H, t + L] v
     sent a packet to the address u is sending from, and x is the address v
     used for that packet.

The receiver sees the address the packet came from.

If the address now belongs to another node, the packet goes to that node.
Addresses are reused, as with carrier NAT.

## Realistic limits on addresses

Without these limits the task is either trivial or impossible, and in both
cases the answer tells us nothing about real phones.

1. A closed node gets a new address every time it comes online or switches
   networks (Wi-Fi ↔ cellular, roaming).
2. Within one network, a closed node's address changes no more often than once
   every τ_min, and τ_min ≫ L. Think minutes, not milliseconds.
3. A person uses only a few networks: home, work, cellular. Back on the same
   network, the node often gets the same IP, but the port may differ.
4. An open node changes its address rarely, about once a day or less. After
   going offline it comes back on the same address.
5. The share of open nodes, p_open, is above zero. Open nodes also go offline,
   sometimes many at once.
6. H, the time a NAT hole stays open, is from tens of seconds to a few
   minutes. RFC 4787 asks for at least 2 minutes, but mobile carriers often
   use less.

The numbers for items 2, 3, 5 and 6, and the share of cone vs. symmetric NAT,
must come from field measurements. Until then they are parameters.

## What a node knows

- Each node has a disk that survives going offline.
- A node knows only what it has received in packets, what it learned when
  adding contacts, and its own clock.
- A packet may carry anything, including other nodes' addresses.
- There are no shared services: no server, no directory, no broadcast. The
  only way into the network is through addresses learned this way.
- Nodes do not know N.
- Clocks are local and may drift by a bounded amount.

## Contacts and messages

**Friends.** The friendship graph F(t) changes over time.

- **Add A–B at time t.** A and B get each other's keys and current addresses,
  as when two people meet and scan each other's code.
- **Remove A–B at time t.** This is a local action by A: from then on, A does
  not accept messages from B. B does not have to learn about it.

**Messages.** "A writes to friend B at time t₀" happens while A is online.

**Relaying.** Any node may forward and store messages for others. Messages are
encrypted end to end.

## The algorithm

The algorithm is the same set of rules on every node: what to store, whom to
send what, and when. A node decides using only its own disk, the packets it
receives and its clock. Randomness is allowed.

## Success criteria

### 1. Delivery (the main metric)

For a message m = (A, B, t₀):

- t_w is the first moment at or after t₀ when B is online;
- the ideal arrival time is T* = max(t₀ + k·L, t_w + L) + L, where k ≤ 10 is a
  simulation constant;
- the message is a success if B receives it no later than T* + 5 s.

Meaning of T*: the message reaches some node next to B within k hops, and B,
once online, asks that node for it and gets the reply.

A message is not counted if B is never online after t₀.

**Ceiling.** Some messages cannot be delivered by any algorithm in a given
scenario. We count only messages that are *reachable*: messages for which
there is a sequence of packets, allowed by the delivery rules above, that
gets the message to B by T* + 5 s. This check ignores what nodes know. It is
the best an all-knowing algorithm could do.

**Delivery score** = delivered successes / reachable messages.

### 2. Adding a contact

The first message in each direction after adding is judged by metric 1.

### 3. Removing a contact

After A removes B, A never accepts a message from B. This must hold 100% of
the time; it is a constraint, not a score.

### 4. Cost

Per node:

- packets sent and received per hour online;
- radio wakeups per hour;
- bytes stored, including other people's messages.

Each must grow no faster than polylog N. In the simulation we check this by
measuring the curve at several N. Absolute limits per phone (battery, traffic)
will be set separately.

**The goal:** the highest delivery score with removal at 100% and cost within
limits.

## Scenarios

A scenario fixes everything the algorithm does not control:

- the class of each node;
- when each node is online;
- when addresses change and what they change to;
- changes to the friendship graph;
- which messages are sent and when.

There are two modes:

- **Random scenarios** from realistic distributions. They give the delivery
  score with a confidence interval. Millions of runs are fine.
- **Worst-case search.** Look for scenarios, within the limits above, where a
  given algorithm fails. These are counterexamples to study. They are not part
  of the score.

All algorithms are compared on the same scenarios.

## Parameters

| Parameter | Meaning |
|---|---|
| N | number of nodes |
| L | time for one packet |
| H | how long a NAT hole stays open |
| k | hops allowed in the ideal time T* |
| τ_min | minimum time between address changes within one network |
| p_open, cone/symmetric share | node classes |
| distributions | online time, network switches, friendships, messages |

## Out of scope for now

- Attackers other than a removed contact: forged addresses, Sybil nodes,
  eclipse attacks, censorship of open nodes.
- Metadata privacy: who learns whose address and friends.
- Groups, media, multiple devices per person.
