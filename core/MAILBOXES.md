# Mailbox nodes: who keeps a message while the recipient is offline

Alice writes to Bob, but he is offline. When he comes back, she may be offline herself. Without help the message would wait until both are online at the same moment, and that may never happen.

So Alice leaves the encrypted message on the devices of a few other Mesh users, and Bob collects it from them later. This document explains how these devices are chosen, how a message gets there and back, what they can see, and what can go wrong. It is for developers and for anyone who wants to check the design.

The code is in `Mailboxes.java` (the logic), `Contacts.java` (which open nodes we know), `MailStore.java` (what we keep for others), `TcpLinks.java` (connections) and `OverlayPacket.java` (signed packets). All numbers are in `Settings.java`. Names like `replicas` below are settings. The decisions were tested in a [model](../sim/model/README.md).

## The words used here

- **Open node.** A device that others can connect to from the internet. Most devices cannot be reached this way: a home router or mobile operator drops connections that nobody inside asked for (this is called NAT). An open node is usually a computer or phone at home whose router has a public address and forwards a port. On mobile data a device never becomes one (`serveOnMetered=false`), because this would cost its owner traffic and battery.
- **Mailbox nodes of a user.** Five open nodes (`replicas`) that keep mail for this user. An open device is also one of its own mailbox nodes.
- **Mailbox list.** The addresses of a user's mailbox nodes. Everyone the user exchanges packets with has it, and so does everyone with one of the user's contact links. In the code it is called a record.
- **Item.** One numbered entry in a private chat: a message, a part of a picture, a reaction and so on. A mailbox node keeps items without knowing what is inside.

"Contacts" below means everyone your device exchanges packets with: the people you added or accepted, and members of your groups. It does not include strangers who came by your public link and wait for your answer. The app sends them nothing and takes from them only the list of their own mailbox nodes, to be able to answer later.

## How it works

**1. Learning about open nodes.** Every packet to a contact carries our mailbox list, up to 4 open nodes that answered us lately (`sampleSize`), and our own address if we are open. The recipient remembers these nodes and which contact named them. A node can get into this memory in no other way, and one contact can fill at most 16 places in it (`contactsPerFriend`).

**2. Finding out whether we are open.** Every 30 minutes (`probeEveryMs`), unless it is on mobile data, the app listens on a TCP port and asks an open node to connect back to it. If the connection comes within 15 seconds with the right number, the device is open, and it now knows its own public address. Contacts with a direct connection to us are asked to make the same check. This helps when we know no open node yet. A node connects back only to the IP address that the request came from, at most once a minute, so nobody can use it to bother someone else.

**3. Choosing our mailbox nodes.** Every user has an id, a number made from their key. Of the open nodes we know, we take the 5 whose ids are closest to ours. Closeness is measured with XOR, as in Kademlia, a well-known algorithm for networks without a centre. If possible, each node comes from a different contact: then one hostile or deceived contact can spoil only one of the five. Nodes are tried one at a time. We send a greeting (`HELLO`) and wait 10 seconds for the answer.

**4. Staying connected.** We keep a TCP connection to each of our mailbox nodes and send `HELLO` every 9 minutes (`greetMs`). The interval must be shorter than the time after which a NAT forgets an idle TCP connection. We assume at least 15 minutes, and have not measured it. The node answers with our mail, or with an empty `MAIL` if there is none. A node that does not answer is replaced at once.

**5. Telling our contacts.** They get a new mailbox list in two cases: while we are still collecting our first 5 nodes, and when fewer than 2 of the nodes they know are left. Other replacements are not announced. One working node is enough to reach us, and every new list costs a packet per contact. We go on checking replaced nodes once an hour for a day (`formerKeepMs`), because someone may have left mail there.

**6. Sending.** If a direct connection did not deliver an item within 5 seconds (`directFirstMs`), or there is no direct connection, the sender gives a copy to each of the recipient's mailbox nodes (`STORE`). The node saves it and answers `STORED`.

- A node that does not answer is tried again after 15 seconds, then after twice as long each time, up to 10 minutes.
- A node keeps at most 512 KB from one sender for one recipient (`storeDepositorBytes`). The sender does not go beyond this. The rest follows when the recipient has taken the first part. One picture fits, a series of pictures does not.
- When all nodes have an item but there is still no confirmation, the sender gives it to them again every 6 hours (`redepositMs`), in case they have lost it.
- Confirmations and the sender's own mailbox list are left in the same way, as an item with number 0. Otherwise the other side would not know that a message has arrived until both are online.

**7. Receiving.** A mailbox node sends mail over the connection that the recipient keeps, at once or after the next `HELLO`. The recipient accepts mail only from its own mailbox nodes, and takes items only in order. An item that came too early waits in memory, up to 64 of them, until the missing one arrives. Then the recipient sends a signed list of what it has taken (`TAKEN`), and the node deletes these items. Nobody else can delete them. What is not taken is deleted after 7 days (`storeTtlMs`).

**8. Copies between nodes.** The recipient tells each of its mailbox nodes about the others. A node copies every item once to each of them. So mail is safe even if the sender reached only some of the nodes, or if the recipient has replaced one. An item is copied to at most 16 nodes in total: otherwise a forged list of nodes could make a mailbox node send mail anywhere.

**9. When an open node changes its network.** If it is still online, for example when a phone leaves home, it copies everything it keeps to the other mailbox nodes of each recipient. A device that is simply switched off cannot do this. Then the copies from step 8 have to be enough.

## How many mailbox nodes

A message is late if all mailbox nodes of the recipient are unreachable at once. More nodes make this less likely, but the cost grows with each of them: the sender uploads more copies, and open nodes store and send more.

We chose 5 with the help of the [model](../sim/model/README.md#how-many-mailbox-nodes-and-how-often-to-copy). It simulated 300 devices for 48 hours, three times, with 8,722 messages. A message is on time if it comes at most 5 seconds later than the best delivery that was possible. In the end every message arrived, with any number of nodes.

| Mailbox nodes | On time, variant A | On time, variant B | Battery per day, Android in background (A) | Traffic of an open node, in / out (A) |
|---|---|---|---|---|
| 2 | 94.5% | – | 2.7% | 0.42 / 0.76 kbit/s |
| 3 | 97.4% | 99.0% | 2.9% | 0.63 / 1.08 kbit/s |
| **5** | **99.0%** | **99.3%** | **3.1%** | **1.10 / 1.89 kbit/s** |
| 8 | 99.7% | 99.3% | 3.2% | 2.02 / 3.85 kbit/s |

Neither variant is exactly this app. Variant A (`kademlia-trust`) is closer in cost. Variant B (`kademlia-local`) is closer in the way it chooses nodes, but needs 6 to 9 times more packets, because it searches for nodes over the network, and the app does not. After 5 nodes there is little left to gain in variant B, while the cost keeps growing.

With 5 nodes an open device in variant A carries about 30 MB a day. This depends little on how many people use Mesh. It depends on how many of them are open: if there are ten times fewer open devices than in the model, each one carries about ten times more. The model had 9–21% of online devices open, a number we made up. If real devices turn out better or worse, `replicas` can be changed in `mesh.properties` without a new build.

**Why copies are made at once and not every hour.** In Kademlia, nodes copy data on a timer because they do not know each other. Here the recipient names its nodes, so they can copy as soon as there is something to copy. In the model, more frequent copying helped and cost more: 98.2% on time with copies every 60 minutes, 99.0% with 20, 99.3% with 10 (variant A, 5 nodes). Copying at once should give the benefit without constant traffic. The model did not test this.

## What a mailbox node can see

It cannot read messages. It can see:

- the recipient's id and the sender's public key, for every item;
- the number, size and time of every item;
- the IP addresses of the recipient and of the sender;
- which users keep a connection to it, when they are online, and the addresses of their other mailbox nodes.

This is enough to learn a part of who writes to whom. Connections to mailbox nodes are signed but not encrypted, so an internet provider or the owner of a Wi-Fi network on the way sees the same things. We do not know how to hide this without servers and at a reasonable cost. It is part of P0-3 in [ISSUES.md](../mobile/direct/ISSUES.md).

There is also a price for being an open node: your id and IP address are passed from contact to contact, to people you do not know.

## Known problems

- **Android in the background.** The app runs as a service with a permanent notification and starts after a reboot. In deep sleep an alarm wakes it every 9 minutes, but Android may delay the alarm to about 15 minutes. The app asks for an exception from battery limits and shows a card on its first screen while it is missing. If the phone maker's software still stops the app, mail waits until it is opened. See P1-4.
- **Battery on mobile data.** A greeting every 9 minutes wakes the radio about 160 times a day. In the model this costs 2.9–3.1% of the battery per day in variant A. It has not been measured on phones.
- **Windows Firewall.** The first time the app listens on a port, Windows asks for permission. If the user refuses, the computer does not become an open node.
- **An open node that stops being open.** If the check in step 2 fails later, for example because a port on the router was closed, the app still considers itself open until its network changes or it restarts. Its contacts keep using an address that no longer works, and find out only when it does not answer.
- **Clocks.** Signed packets more than 15 minutes old or in the future (`clockSkewMs`) are refused. A device with a wrong clock cannot use mailbox nodes.
- **Repeated packets.** Within these 15 minutes someone who recorded a `HELLO` can send it again and receive the recipient's mail. The mail is encrypted, and they cannot delete it. They learn what the section above lists. If `HELLO` comes more often than every 5 seconds, the node answers without mail.
- **Spam.** One key can take 512 KB per recipient and 2 MB on a node in total. A node keeps at most 2 MB for one recipient, mail for at most 1,000 recipients, and 32 MB in all. But keys are free: someone who creates many of them can fill the space of one recipient or of the whole node. The node cannot tell a contact from a stranger. See P0-3.
- **Group members can suggest nodes too.** A member of your group whom you do not know counts as a contact here and can fill up to 16 places in the memory of open nodes.
- **Local addresses.** The app does not check whether an address in a mailbox list is public. A contact could make it connect to a device in your local network. It would send only Mesh packets there.
- **Hostile nodes.** Someone who makes friends with real users can become a mailbox node for their contacts and quietly throw mail away. Choosing nodes only through contacts, each through a different one, was the best of the variants we tried, but it does not solve this. In the model with 10% hostile nodes, variant B delivered 98.4% on time when they had no friends, 70.3% with 3 friendships per hostile node, and 44.8% with 30.
- **The model is not the app.** Real numbers will be different. The field test has to measure them.

## Adding a new kind of content

This layer does not know what an item contains. The app tells it through the interface `Mailboxes.Host` which items are not confirmed yet, and encrypts them. A new kind of content therefore needs no change here: see [CONTENT.md](../mobile/direct/CONTENT.md#adding-a-new-kind). An item can be at most 3,500 bytes when it is encrypted (`storeItemBytes`), which is why pictures are cut into parts.

Channels work differently, because 5 copies for each of 10,000 readers would be too many: see [CHANNELS.md](../mobile/direct/CHANNELS.md).

## Log events

| Event | Meaning |
|---|---|
| `MAILBOX_OPEN` / `MAILBOX_CLOSED` | The check showed that this device is open / not open |
| `MAILBOX_ANNOUNCE 5` | Contacts will get a new mailbox list with 5 nodes |
| `MAILBOX_SILENT` | A mailbox node did not answer and is being replaced |
| `MAILBOX_FRIEND p1 5` | We learned a contact's mailbox list with 5 nodes |
| `MAILBOX_STORED p1 #57 3` | Item 57 for this contact is now on 3 nodes |
| `MAILBOX_NETWORK` | The network changed, and connections were closed |
| `MAILBOX_HANDOFF 12` | We were an open node, changed the network, and copied 12 items to other nodes |
| `RX p1 #57 MAILBOX` | An item came through a mailbox node |
| `MAILBOX_ERROR`, `MAILBOX_LOAD_ERROR`, `MAILBOX_WRITE_ERROR`, `MAILBOX_HINT_ERROR`, `MAILBOX_BAD_FRAME` | Something could not be sent, read, saved or understood |
