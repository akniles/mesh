# How two devices find each other

To send something over the internet, a device must know the other device's current address. Phones change their address all the time, and there is no Mesh server that could tell it. This document explains where the app gets addresses from. It is for developers, and for anyone who wants to know what the public servers it uses can see.

The app has three ways. It tries them in this order:

1. **The contact link.** It lists devices that keep mail for its owner.
2. **Fresh addresses inside messages.** They let two people move to a direct connection.
3. **A public broker**, a server run by someone else. The app uses it only if the first two ways did not help.

In a local network none of this is needed: devices find each other by broadcast.

Two terms are used below. An **open node** is a device that anyone can connect to from the internet. A **mailbox node** is an open node that keeps encrypted messages for a particular person until they come online. [MAILBOXES.md](MAILBOXES.md) explains both.

## 1. The contact link

Code: `ContactLink.java`, `Invites.java`.

A link, `mesh://contact/3/…`, says who its owner is and lists the owner's mailbox nodes with their addresses. Whoever adds the link can leave the first message on these nodes at once, even if the owner is offline.

There are two kinds, and they differ only in the secret code inside. A **personal invitation** («Пригласить друга», Invite a friend) has a new code each time and lets one person in. The **public link** («Общая ссылка») has the same code for everyone and only lets people ask. What this means for safety is explained in [SECURITY.md](../mobile/direct/SECURITY.md#strangers).

- **Length.** About 220 characters without mailbox nodes and about 370 with five nodes that have IPv4 addresses, for a short name.
- **It gets old.** Mailbox nodes change. If all nodes in a link are gone, the first message has to wait for the third way. People who already write to each other do not need a new link: the current list comes with every packet.
- **It shows IP addresses** of the devices that keep your mail. If your own device is an open node, a personal invitation has your address too. The public link has it only if your device is your only mailbox node.
- **It works without nodes too.** The app then warns you that the first message will arrive only when both people are online.

The app ignores local addresses in a contact link. Otherwise a stranger's link could make it connect to devices in your home network.

## 2. A direct connection

Code: `UdpAddress.java`, `Net.java`.

Most devices are behind **NAT**: a home router or a mobile operator puts many devices behind one public address and drops packets that nobody inside has asked for. Such a device does not know its own public address, and nobody can contact it first.

Any open node can tell the device its address. The device sends a question over UDP, and the node answers with the address the question came from. The question and the answer use the format of STUN, the usual protocol for this (RFC 8489), but no STUN server is needed. If a node does not answer, the app asks the next one. A device that has a public address of its own, which is common with IPv6, sees it without asking.

The app writes its addresses and the current time into every packet, also into those it leaves on mailbox nodes. A direct connection then starts like this:

1. Alice leaves a message for Bob on his mailbox node. Her address is inside.
2. Bob collects the message and starts sending UDP packets to Alice's address. He also leaves a confirmation with his own address.
3. Alice starts sending UDP packets to Bob. Each NAT now sees that its own device has asked for packets from the other side, and lets them in.

An address older than 10 minutes (`addressFreshMs`) is not tried, because the NAT has probably forgotten it. If an address changes during a conversation, the app sends the new one through the mailbox nodes. It stops doing so 10 minutes after the last message (`talkingMs`): otherwise every change of network would cost a packet for every contact.

Some NATs are **symmetric**: they use a different public address for every destination. If both sides have one, a direct connection is not possible, and messages keep going through mailbox nodes.

## 3. The last way: public brokers

Code: `Rendezvous.java` decides when and what to send, `Broker.java` speaks the protocol, MQTT over TLS.

A **broker** is a server that passes short messages between everyone who is connected to it. Each message is sent to a **topic**, a name that others can listen to.

The first two ways are not enough when both people have no mailbox nodes yet, when all nodes in a link are gone, or when two members of a group do not know each other's addresses. Then the app looks for the other person through a broker.

**Only a greeting goes through a broker:** name, addresses and mailbox nodes. A message never does. After the greeting, messages go directly or through mailbox nodes.

### When the app connects to a broker

- For 10 seconds (`brokerAfterMs`) no mailbox node has been keeping our mail. Without a broker nobody could reach a new user.
- A message has waited for 10 seconds, there is no direct connection, and none of the contact's mailbox nodes has taken it.
- A mailbox node has had the message for a day (`brokerAfterStoredMs`), but there is no confirmation. The contact may have changed all its nodes.
- Every 6 hours for 2 minutes (`brokerCheckMs`, `brokerListenMs`), in case someone with an old link is looking for us.

The rest of the time the app is not connected to any broker.

### How often it sends

The pause between greetings to one person grows: 15 seconds, 30 seconds, a minute, and so on up to an hour. Alone this would be slow: the other person could come online right after a greeting and wait up to an hour for the next one. So when the app connects, it also says "I am here" in the topics of its contacts, and in topics for people who have only a link: one for the public link and one for each personal invitation that still works. Whoever is looking for it hears this and repeats the greeting, at most once in 10 seconds.

### What the broker sees

Anyone can listen to a public broker, so we assume that everything sent there is public.

| What | Visible? |
|---|---|
| Text and pictures | No, they are never sent there |
| Names, keys, user ids | No, they are encrypted |
| Addresses and mailbox nodes in a greeting | No, they are encrypted |
| Who writes to whom | Not from the data. The owner of the broker can compare IP addresses: one device sends to a topic, another one listens to it |
| Your IP address and the time you connect | Yes, to the owner of the broker |
| About how many contacts and unused invitations you have | Yes, to the owner of the broker, from the number of topics you listen to |

How this is done:

- **Topics.** Every pair of contacts has two topics, one in each direction. The name of a topic is a hash of a secret that only the two devices can compute and of the current 6-hour period. An outsider can neither compute it nor see that today's topic and yesterday's belong together. Near the end of a period the app listens to both the old and the new topic, so clocks may differ by up to 15 minutes.
- **The first contact.** The owner of a link does not know who has received it, so there is no common secret yet. The new person writes to a topic computed from the code in the link and encrypts the greeting with a one-time key. The owner learns who it is only after decrypting the greeting. If the person came by the public link, the app does not answer until the user accepts them.
- **Size.** Every greeting is padded to a multiple of 1 KB.

**What someone with your link can see.** They can compute the topics for a first contact. As long as the code in the link works, they can see when you connect to a broker. They cannot see whom you talk to.

Greetings are protected by permanent keys. Whoever steals these keys can decrypt recorded greetings and see the addresses in them, but no messages, because there are none.

### Which brokers

The setting `brokers` in `mesh.properties` is a list of `host:port` separated by commas. The app connects to all of them at once. Two people find each other if they share at least one working broker. An empty value turns the third way off.

The default is `test.mosquitto.org:8886,broker.emqx.io:8883`. **These two are not suitable for a release.** Both are test servers. The owners of [the first](https://test.mosquitto.org) ask not to rely on it for anything important, and the owners of [the second](https://www.emqx.com/en/mqtt/public-mqtt5-broker) ask not to use it in production. A release needs others, for example several brokers run by different people.

## What was checked

On 2026-12-26 the real client was run in Docker. Every participant had its own container, and there was one Mosquitto broker with TLS. NAT was imitated by replacing the UDP sockets inside the program, and TCP went without NAT. These test programs are not in the repository, so the runs cannot be repeated from it.

| Situation | Result |
|---|---|
| No brokers. Bob is off, and Alice writes to him for the first time by his link | The message was on 2 of 2 nodes in less than a second. Bob received it right after he started, and 3 seconds later the connection was direct |
| No brokers. Alice changes network during a conversation | The message came through a mailbox node, and the direct connection was back after 8 seconds |
| Both behind symmetric NAT | Messages go through mailbox nodes |
| Bob has no nodes, and the first broker in the list does not work | They met through the second broker, the message arrived after 13 seconds, then the connection was direct |
| All nodes from the link are gone | The message arrived when Bob made his regular check of the broker |
| A group where two members do not know each other | They found each other through the broker, and the post arrived |
| Topics change 5 times in a row, with a period shortened to 20 seconds and a broker in memory | Greetings arrived in every period, and no topic was used in two periods |
| Listening to everything on the broker | No keys, names, tokens or text |

Each situation was run between one and five times. This checks the logic. It says nothing about how often it works.

**Not checked:** real NATs and mobile networks, IPv6, phones, the default brokers (the office network where this was tested blocks them), and battery use.

## Known limits

- **The first users.** While there is no open node at all, people can meet only in a local network or through a broker.
- **The number of open nodes is unknown.** If there are too few, there will not be enough mailbox nodes, and apps will stay connected to a broker all the time. The [model](../sim/model/README.md) has 9–21% of online devices open, but this follows from parameters we made up. It is the first thing to measure.
- **UDP at an open node.** A device checks only that it can be reached over TCP. If its router does not let UDP in, it cannot tell others their addresses, and they have to ask another node.

## Log events

| Event | Meaning |
|---|---|
| `ADDRESS_CHANGED v4` | An open node told us our new public address; `v6` for IPv6 |
| `BROKER 1 online` | Connected to the first broker in the list |
| `BROKER 1 ...Exception` | Could not connect, or lost the connection. The app will try again later |
| `BROKER_HELLO p1` | Sent a greeting to this person; with `invite` at the end if they do not know us yet |
| `BROKER unneeded` | Brokers are not needed any more, disconnected |
