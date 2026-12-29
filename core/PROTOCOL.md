# Mesh Protocol: what it must do

Mesh Protocol delivers data between two devices without servers that everyone depends on. The messenger is an app on top of it.

This document says what the protocol promises, what it leaves to the app, and how far today's code is from that. If the code and this document disagree, one of them has a bug. How the protocol does its work is explained elsewhere: [RENDEZVOUS.md](RENDEZVOUS.md) (finding a node), [MAILBOXES.md](MAILBOXES.md) (keeping data for a node that is offline) and [SECURITY.md](../mobile/direct/SECURITY.md) (encryption).

> This is a draft. The requirements may still change, and the exact bytes of a packet are written down only in the code.

## Words

- **Node.** One installation of an app that uses the protocol. A node *is* its key: whoever has the key is the node. The protocol does not know people. A person with two devices is two nodes.
- **State of a node.** Online or offline. An online node is **open** if anyone can connect to it from the internet, and **closed** if a home router or a mobile operator lets in only answers.
- **Peers.** Two nodes that have agreed to exchange data, usually because one gave the other a link.
- **Connection.** Two online nodes can send packets to each other right now. Connections appear and disappear all the time.
- **Path.** A chain of connections between two nodes at one moment. The nodes in between may belong to strangers.
- **Path over time.** The same, but the connections may exist one after another. Alice is connected to Carol in the morning, and Carol to Bob in the evening. Alice and Bob are never online together, but Carol can carry the data. Every path is also a path over time.
- **Component.** All nodes that have a path to each other at one moment.
- **Item.** A piece of data from the app, up to 2 KB. Items from one node to another are numbered 1, 2, 3 and so on. The protocol does not look inside.
- **Confirmation.** The recipient's word that the item is on its disk. Nobody else can give it.

## Requirements

"Peers" is important in R2 and R3. We do not promise to keep the whole network in one piece: two strangers do not need a path to each other. A node also learns about others only from its peers, because this protects it from attackers. In our [model](../sim/model/README.md#with-an-attacker-who-has-no-friends) with 10% hostile nodes, 97% of messages came on time this way, and 31% when anyone could offer to keep mail. The protection is weak against an attacker who makes friends with honest users: see R5 below.

| | Requirement | Target |
|---|---|---|
| **R1. No centre** | A node makes its own key. Its link is enough to reach it. No server is necessary, neither ours nor anyone else's | Everything below holds with all public servers switched off |
| **R2. Finding a path** | If there is a path between two peers, the protocol finds it, also through other nodes | T = 10 seconds in 99% of cases |
| **R3. Surviving losses** | When a part of all nodes disappears at once, the remaining peers find a path again within T, if there is one | X = 25% of the nodes |
| **R4. Certain delivery** | The sender keeps an item until it is confirmed. If two peers stay in one component long enough, the item arrives. There are no exceptions | 100% |
| **R5. Probable delivery** | If there is only a path over time, the item arrives with probability P. This cannot be certain: the node in the middle may disappear | P = 99.9% on time. With 10% hostile nodes 99% |
| **R6. Exact and private** | The recipient gets exactly the items that were sent, once and in order. Only the two peers can read them, and nobody can write in their name | 100% |
| **R7. Limited cost** | Battery, traffic and disk of a node are limited, whatever others do | Phone in the background: 2% of the battery and 5 MB of mobile data a day. At most 50 MB on the disk for others |

**Where the numbers come from.** T, P and the costs are the targets U1, U3, S1 and E1–E3 in [PROBLEM.md](../sim/PROBLEM.md#scorecard), which also defines "on time" and says how to measure them. X is new and follows from P. A node has 5 mailbox nodes. If 25% of all nodes disappear independently, all five are gone with probability 0.25⁵, about 0.1%. Real losses are not independent, so this is only a first target.

**Conditions.** R4 and R6 hold only if both nodes keep their disks and nobody has stolen their keys.

## Where the code is today

| | State | What is missing |
|---|---|---|
| R1 | Partly | If a node has no mailbox nodes, or all nodes in its link are gone, a peer in another network finds it only through a public broker, a server run by others ([P0-1](../mobile/direct/ISSUES.md)) |
| R2 | Partly | A path is found directly or through open nodes. A path through a closed node, for example a common friend, is not used ([P1-2](../mobile/direct/ISSUES.md)). The time was never measured on real networks |
| R3 | Not measured | With direct connections alone it fails: in the [simulated internet](../sim/runtime/WAN.md) 31 of 92 online nodes had a connected peer after two minutes, and 50 could have had one. No simulation runs the mailbox nodes of the real code. An open node that stops being open does not notice it, so peers go on using a dead address |
| R4 | Written, for the paths of R2 | Checked only on one computer, with random losses, repeats and restarts |
| R5 | Not reached in the model | 99.0% and 99.3% in the two variants most like our code. With 10% hostile nodes 98.4% if they have no friends, 70% with 3 friends each, 45% with 30: [this is not solved](../sim/model/README.md#with-an-attacker-who-has-friends). Mailbox nodes keep an item for 7 days, and the sender puts it there again only while it is online |
| R6 | Written | There was no external audit |
| R7 | Partly | The space for others is limited in the code (32 MB). The model gives 2.9–3.1% of the battery a day. A phone was never measured |

## What belongs where

**The rule: the protocol gets only what every app needs and what an app cannot do itself.** A chat, a file synchroniser and a sensor all need delivery. Only the chat needs names.

| Protocol | App |
|---|---|
| Keys of nodes, links | Names, people, a person with several devices |
| Finding nodes, connections | Meaning of an item: text, picture, reaction |
| Encryption, confirmation, order | History, what the user has read |
| Keeping packets for others, limits | Groups: an item for each member |
| Refusing a node that has no link or is blocked | Deciding whom to accept or block |
| Reasons, as codes | Words, screens, notifications |

An app talks to the protocol through a small interface: "I have written item 58 for this node", "here is item 12 from that node, save it", "that node has confirmed everything up to 57". In our code this is `Node` and `Node.App`, described in [README.md](README.md#how-to-use-it).

### Where the code breaks this rule

- **The name of the user is in the core.** `Identity` holds it, and it is in every link and every packet. Instead, a link should carry a few bytes from the app that the core does not read.

### Not decided

1. **Channels.** One author and thousands of readers cannot be served with an item for each reader. Today channels belong to the messenger and use open nodes through an extension. If a second app needs the same, "one to many" becomes a second service of the protocol.
2. **Who can see who talks to whom.** The table above says nothing about it, and today mailbox nodes and network operators can see it ([P0-3](../mobile/direct/ISSUES.md)). An anonymous messenger needs a requirement here. We do not know yet what can be promised at a reasonable cost.
