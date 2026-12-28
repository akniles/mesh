# The problem in exact terms

This document describes the task that a delivery algorithm for Mesh has to solve: what the network is like, what phones can do, what an attacker can do, and how we measure success. It is for people who want to propose an algorithm or check our reasoning. It uses some mathematics. The [model](model/README.md) is a program that follows these rules with a few differences: it has no IPv6, and homes and workplaces keep their address for some days. [PLAN.md](PLAN.md) says what is done.

**The task in one paragraph.** Friends want to send each other messages. There are no servers. Most devices cannot be contacted first, addresses change all the time, phones sleep, and every use of the radio costs battery. Some devices belong to an attacker. We look for an algorithm that delivers messages almost as fast as is possible at all, costs a phone at most 2% of its battery per day, and goes on working under attack.

**Where we are.** No algorithm reaches all targets yet. The best ones deliver about 99% of messages on time, not 99.9%, and use about 3% of the battery per day ([results](model/README.md#results)).

The model leaves out much of the real internet and real phones. The next table lists what, and why we think that a solution found here can still work on real phones.

## What we simplified, and why

| In reality | In the model | Why we accept it |
|---|---|---|
| Continuous time, varying latency, clock drift | Rounds of fixed length L | Latency only scales time |
| Packet loss | No loss | Retries deal with loss. To be checked in PLAN stage 6 |
| Addresses get reused (carrier NAT) | Addresses never repeat | With end-to-end encryption a packet to the wrong node is just a lost packet |
| Open nodes change their address, move or stop running the app | An open node leaves for good with probability λ per day | A new address is the same as a new node. Without this row, mailbox nodes look far more reliable than they are. To be checked in PLAN stage 6 |
| UDP hole lifetime from 10 s to over 200 s | H = 60 s for every node | Most NATs close a UDP hole within a minute ([Richter et al., IMC 2016](https://www.icir.org/christian/publications/2016-imc-cgnat.pdf)); other values in PLAN stage 4 |
| Network switches follow the day (home, work, cellular) | Switches happen at a constant random rate | Worst-case search covers the patterns |
| Android Doze and per-vendor background limits | Android in background keeps the network | Optimistic; the energy cost is still counted |
| Removing a contact | Not part of the model | It is a local filter on A's side and always works |

Push notifications through Apple or Google are not used. They need one owner of
the app's push key, and Mesh should not depend on an owner.

**NAT** below means a home router or a mobile operator that puts many devices
behind one public address and drops packets that no device inside has asked for.
A **hole** is the permission that a NAT gives for a while after a device has
sent something out: answers from that address may come in.

## The network

**Time.** Rounds t = 0, 1, 2, …, each of length L. A packet sent in round t
arrives in round t + 1. Derived constants:

- h = H / L, the UDP hole lifetime in rounds (H = 60 s);
- h_tcp = H_tcp / L, the TCP mapping lifetime in rounds;
- δ = 5 s / L, the grace period in rounds.

**Nodes.** A set V of N nodes. Each node is a device of one kind: an iPhone,
an Android phone, or a desktop. Each node has a class c(v):

| Class | Real-world meaning | Share |
|---|---|---|
| O, open | Public IP, no NAT | p_O > 0 |
| C, cone | NAT that shows one address to everyone | p_C |
| S, symmetric | NAT that shows a different address to every destination | p_S |

A node knows its own class: it can test it by asking an open node to reply
from a different address.

**IPv6.** Some nodes also have IPv6 in their current network. Between two
nodes that both have IPv6, the packet goes over IPv6, and the receiver
behaves as class O if it is open, and as class C otherwise: an IPv6 firewall
lets in packets from addresses it recently sent to, and there is no port
translation, so there is no symmetric case.

**Device states.** Each node is in one of three states: offline, foreground,
background. Desktops are only offline or foreground. States change as an
independent Markov chain per node, with rates that depend on the device kind.

What a node can do in each state:

| State | iPhone | Android | Desktop |
|---|---|---|---|
| foreground | everything | everything | everything |
| background | nothing, except wakeups | everything, energy counted | – |
| offline | nothing | nothing | nothing |

An iPhone in background wakes up with probability ω per round and is then
online for w seconds. In between it neither sends nor receives. The OS decides
when, the app cannot.

A node is *online* in round t, on_v(t) = 1, when it can send and receive:
foreground, Android background, or inside an iPhone wakeup.

**Addresses.** An open node has a fixed address a_v = (v, 0).

A closed node (C or S) has the address a_v(t) = (v, s_v(t)), where s_v counts
its sessions. A new session starts:

- every time the node comes back from offline;
- every time the node switches networks, with probability σ per round while
  it is not offline.

Moving between foreground and background does not change the address.
Within a session the address does not change. Addresses never repeat.

**Delivering a packet.** Node u sends a packet to address x in round t. The
packet arrives at node v in round t + 1 if all of the following hold:

1. x = a_v(t + 1);
2. on_v(t + 1) = 1;
3. one of these is true, where c is v's class for this packet (IPv4 or IPv6
   as above):
   - c = O;
   - c = C, and v sent a packet to a_u(t) in some round of
     [t + 1 − h, t];
   - c = S, c(u) = O, and v sent a packet to u in some round of
     [t + 1 − h, t];
   - c ∈ {C, S}, c(u) = O, and v holds a TCP connection to u (below).

The receiver sees the sender's address.

The rule for S is a simplification of symmetric NAT. A symmetric node shows
each destination a new address, which exists only after it has sent there.
So it can talk only to open nodes, and only after it speaks first.

**TCP to open nodes.** A closed node v may open a TCP connection to an open
node u. The connection lives while v stays in the same session and sends
something to u at least once every h_tcp rounds. NATs keep TCP mappings much
longer than UDP ones ([RFC 5382](https://www.rfc-editor.org/rfc/rfc5382)
asks for at least 2 hours 4 minutes; carriers often keep less). This is what
lets a phone stay reachable with rare keepalives. TCP between two closed nodes
is not modeled.

## What a node knows

Each node has a disk D_v that survives going offline. The algorithm 𝒜 is the
same function on every node. It may use random numbers:

    (D_v, own class and device state, packets received this round, t)
        ↦  (new D_v, packets to send)

So the algorithm may act differently on open nodes, phones and desktops, but
only through what the node knows about itself. That includes two events the OS
reports: the network has changed (the address is new), and the app has just
come online (started, woken up, or back from offline). The node does not know
its own address. It learns it from the packets it receives.

Nothing is built into the app: no list of open nodes, no address of anything.
Open nodes are ordinary clients that happen to have a public address, and a
node finds them only through its friends and what they know.

A packet is an address and any content, including other nodes' addresses.
Nodes do not know N. There are no shared services: no server, no directory,
no broadcast.

## Friends and messages

**Friends.** The friendship graph F(t) changes over time. When A and B become
friends, they meet in person or exchange a link: each writes the other's key
and current address to its disk, and may pass along any other data from its
disk. This is the only way knowledge enters the network from outside. In
random scenarios, F is a random graph with average degree d, and new
friendships appear at a constant rate.

**Messages.** A message m = (A, B, t₀) is written by A in round t₀, where
AB ∈ F(t₀) and A is online. Any node may forward and store it. Messages are
encrypted and signed end to end.

## The adversary

The adversary controls a set M of nodes, a share q of all nodes. It chooses
their keys, classes and places in the friend graph: a rented server is an
open node, so the adversary's nodes are usually open. Its nodes may do
anything: drop, delay, store, repeat or invent packets, announce false
addresses, flood other nodes, and record everything they receive.

Honest open nodes are ordinary users' desktops and servers: they have
friends. Adversary nodes
have none. An adversary that befriends honest users is left for later.

The adversary cannot:

- break encryption or forge signatures;
- receive packets sent to other nodes' addresses;
- get replies to packets with a forged source address;
- make friends with an honest node unless the scenario says so.

## Energy

Energy is counted for phones; desktops are on power. It is mostly the radio:
the screen and CPU in foreground cost the same for every algorithm.

The radio model, per phone and per network kind:

- the radio is idle;
- a packet sent or received wakes it: t_promo seconds at P_promo watts;
- it stays in a high-power state while packets flow, and for t_tail seconds
  after the last one, at P_tail watts;
- then it is idle again.

| Network | t_promo | P_promo | t_tail | P_tail |
|---|---|---|---|---|
| LTE | 0.26 s | 1.2 W | 11.6 s | 1.06 W |
| Wi-Fi | 0.08 s | 0.12 W | 0.24 s | 0.12 W |

The numbers are from [Huang et al., MobiSys 2012](https://dl.acm.org/doi/10.1145/2307636.2307658).
Newer networks have shorter tails; the energy model is calibrated on real
phones in PLAN stage 9. A battery holds about 55 kJ (4000 mAh at 3.85 V).

## Success criteria

**Deadline.** For a message m = (A, B, t₀):

- t_w = the first round ≥ t₀ in which B is online;
- T* = max(t₀ + k, t_w + 1) + 1, where k ≤ 10 is a constant of the model;
- the deadline is T* + δ.

T* means: the message reaches some node next to B within k hops, and B, once
online, asks that node for it and gets the reply. For an iPhone in background,
t_w is its next wakeup.

**Ceiling.** The ceiling is flooding: every round, every online honest node
sends everything it knows (addresses and messages) to every address it knows,
keeps a TCP connection to every open node it knows, and has no limit on cost.

A message is *reachable* if flooding delivers it by the deadline, and
*eventually reachable* if flooding delivers it before the end of the scenario.
No algorithm can deliver a message that flooding cannot. Proof by induction
over rounds: whatever 𝒜 knows and sends, flooding knows and sends too, and
the delivery rule only gets easier when more packets are sent, because extra
packets only open more NAT holes and keep more connections alive.

So the score does not punish an algorithm for what is impossible. A group of
friends with no open node among them, or a recipient who never comes online,
just drops out of the count.

## Scorecard

Every algorithm gets all of these numbers, on the same scenarios. The targets
are a starting point. Whoever changes one should say so and explain why.

**Delivery (UX)**

| | Metric | Target |
|---|---|---|
| U1 | P(delivered by the deadline \| reachable) | ≥ 99.9% |
| U2 | P(delivered by the end \| eventually reachable) | 100% |
| U3 | After a new session, time until the node receives a packet from an online friend, 99th percentile, among cases where flooding manages it | ≤ 10 s |

U1 is also reported separately for messages sent right after a friendship
started, for each class pair, for IPv4 and IPv6, and for each device kind.

**Cost**

| | Metric | Target |
|---|---|---|
| E1 | Phone energy in background, per day | ≤ 2% of battery (1.1 kJ) |
| E2 | Phone mobile data in background, per day | ≤ 5 MB |
| E3 | Other people's data on a phone's disk | ≤ 50 MB |
| E4 | Load on an open node: average traffic and disk | ≤ 1 Mbit/s, ≤ 10 GB |
| E5 | Growth of E1–E4 from N = 10³ to the largest N simulated | at most polylog N |

Foreground cost is reported but has no target: the screen dominates there.

**Security**

| | Metric | Target |
|---|---|---|
| S1 | U1 with a share q = 10% of the nodes adversarial, all of them open | ≥ 99% |
| S2 | B accepts exactly the messages A sent, each once | 100% |
| S3 | Messages stored in a mailbox that did not come from the owner's friends | 0 |
| S4 | Metadata leaked to the adversary: share of friend pairs it can link, and share of honest nodes whose address it learns without being their friend | reported; target set after the first numbers |

S1 is also reported as a curve over q.

## What follows: every node needs an open node

A node that has just got a new address can reach only open nodes.

To get into a closed node w, the sender's address must be one w recently sent
to. But a new address is known only from packets its owner sends after
getting it, and none of those got into a closed node yet. So the first
accepted packet after every address change goes to an open node. After that,
the algorithm can introduce closed nodes to each other and create direct links
between them.

So each node must always know at least one open node that is online, despite
open nodes going offline too.

## What follows: a phone can keep one connection, not one per friend

A keepalive is a small packet that keeps a hole or a connection open. On LTE one
wakeup of the radio costs about 0.3 + 12.3 ≈ 12.6 J. A UDP keepalive every
60 s is 1440 wakeups a day, about 18 kJ, a third of the battery. The E1 budget
of 1.1 kJ allows about 90 LTE wakeups a day, one every 16 minutes, and that
includes incoming messages.

So a phone in background cannot keep UDP holes open. It can keep one TCP
connection to an open node, if the carrier's NAT keeps it for 16 minutes or
more, and it cannot keep a link to each friend.

## Scenarios

A scenario fixes everything the algorithm does not control: device kinds,
classes, IPv6, device states, sessions, friendships, messages and the
adversary. All algorithms, and the flooding ceiling, run on the same
scenarios.

- **Random scenarios** come from the processes above. They give the scorecard
  with confidence intervals. Millions of runs are fine.
- **Worst-case search** lets an adversary pick scenarios within limits: the
  share of open nodes is at least p_O, at most a share f of open nodes is
  offline at once, and at most a share q of nodes is adversarial. These
  scenarios are counterexamples to study, not part of the score.

## Parameters

| Parameter | Meaning | Value |
|---|---|---|
| N | number of nodes | 10³ and up, to see how cost grows |
| L | round length, one packet's travel time | – |
| H | UDP hole lifetime | 60 s |
| H_tcp | TCP mapping lifetime | 2 min to 2 h |
| k | hops allowed in the ideal time T* | ≤ 10 |
| p_O, p_C, p_S | shares of node classes | p_O from 0.01% to 5% |
| p_6 | share of nodes with IPv6 | 0% to 60% |
| device kinds | shares of iPhones, Android phones, desktops | – |
| state rates | moving between offline, foreground, background | per device kind |
| ω, w | iPhone background wakeup rate and length | – |
| σ | network switches per round | 0 to 20 per day |
| λ | chance per day that an open node leaves for good | – |
| d | average number of friends | – |
| q | share of adversarial nodes | 0% to 30% |
| f | worst-case share of open nodes offline at once | – |

Ranges are swept in PLAN stage 4 instead of being measured in the field.

## Not part of the problem for now

- Groups, pictures, several devices per person.
- Push notifications through Apple or Google.
- Why people should run open nodes. We only keep the load on them low (E4).
