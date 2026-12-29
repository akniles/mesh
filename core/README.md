# Mesh core: delivery without servers

This directory delivers data between two devices, also when they are never online at the same time. It does not know what the data is. Our messenger, [Mesh Direct](../mobile/direct/README.md), is one app on top of it, and other apps can be built in the same way.

This page is for two kinds of readers: those who change the core, and those who want to build an app on it.

> **The interface will change, without warning.** So will the format of the packets. We already know the next changes: the name of the user moves out of the core, and the network should not see the sender of a packet. Do not build anything on this that has to keep working.

## Protocol, core, messenger

| | What it is | Where it is |
|---|---|---|
| Protocol | The rules: what is in a packet, how it is encrypted, when to repeat it. Anyone could follow them in another language | [PROTOCOL.md](PROTOCOL.md) defines what a correct protocol must guarantee. What our code does now is in [RENDEZVOUS.md](RENDEZVOUS.md), [MAILBOXES.md](MAILBOXES.md) and [SECURITY.md](../mobile/direct/SECURITY.md). The exact bytes are only in the code |
| Core | Our implementation of these rules, in Java | This directory, package `mesh.core` |
| Messenger | Chats, groups, channels, pictures, screens | [mobile/direct](../mobile/direct/DESIGN.md), package `mesh.direct` |

## What the core does, and what it leaves to the app

**The core** keeps the device's keys, makes invitations and links, finds other devices, encrypts, repeats until confirmed, removes duplicates, keeps the order, and stores encrypted packets for others.

**The app** decides what an item means, keeps the history, and talks to the user. The core knows only devices, never people. Groups and reactions belong to the app too: for the core a group message is several items for several devices. **The rule: the core gets only what every app needs and what an app cannot do itself.** One thing still breaks it: the name of the user is in `Identity`, and so in every link and packet.

The core does not contain words for the user. It returns a reason, such as `LinkException.Reason.OTHER_VERSION`, and the app finds the words.

> **The code is older than the requirements in [PROTOCOL.md](PROTOCOL.md) and does not meet them.** For example, it does nothing to keep the whole network connected: a device looks only for its own contacts and mailbox nodes.

## How to use it

An app creates a `Node` and implements `Node.App`. The smallest working example is [SimApp.java](../sim/runtime/SimApp.java), about 100 lines. The network simulators run on it, without any code of the messenger.

```java
Node node = new Node(directory, app, new Settings(), Net::new, Vault.UNPROTECTED, null);
synchronized (app) {
    if (node.me() == null) {
        node.setup("Alice", true);         // true: use the internet, not only the local network
    }
    node.start(true);
    String link = node.invitation();       // give it to one person, by any other way
    Node.Peer bob = node.add(linkFromBob); // or use a link that you have got
}
```

`Vault.UNPROTECTED` leaves the key of the files next to them. A real app passes a `KeyProtector` that uses the key store of the system.

### Items

The items for one peer have the numbers 1, 2, 3 and so on. **The app keeps them, and the core asks for them.** So a message is on the disk only once, and there is no moment when the app has a message and the core does not.

| The core calls | The app |
|---|---|
| `written(peer)` | Says how many items it has written to this peer. To send an item, the app only adds it to its own list |
| `item(peer, n)`, `writtenAt(peer, n)` | Returns item `n` and the time it was written. The core may ask again until the peer confirms |
| `acknowledged(peer, before)` | May show the items up to `peer.acknowledged()` as delivered |
| `received(peer)` | Says how many items of this peer it has. The core asks once, at the start |
| `receive(peer, n, ...)` | Saves the item and returns true. **It must be on the disk by then:** the core confirms it, and the peer never sends it again. False or an exception means "later" |
| `came(peer, invited)` | Gets a new peer. With `invited` it used a personal invitation. Otherwise it is a stranger with the public link, and it hears nothing from us until the app calls `node.open(peer)` |
| `forgotten(peer)` | Deletes what it has about this stranger |

An item should not be larger than 2 KB. Larger data has to be cut into several items, as the messenger does with pictures.

### One lock

Everything is guarded by the lock of the `App` object. The core holds it when it calls the app, and the app must hold it when it calls the core.

### Extensions

An app can add a service of its own to the open nodes: `node.mailboxes.extend(...)`. The channels of the messenger work this way. An extension helps only between devices that run an app with the same extension.

## The files

| Part | Files |
|---|---|
| The interface: streams of items, packets, peers | `Node.java`, `LinkException.java` |
| Who we are, links and invitations | `Identity.java`, `ContactLink.java`, `Invites.java` |
| Keys that change with every item | `Ratchet.java`, `OwnKeys.java`, `Pickle.java`, `SafetyNumber.java`, `Outbox.java` |
| Encrypted files on the disk | `ProfileFiles.java`, `Vault.java`, `Aead.java` |
| Direct connection: local network and UDP over the internet | `Net.java`, `UdpAddress.java` |
| Last way to find someone: public brokers | `Rendezvous.java`, `Broker.java` |
| Mailbox nodes | `Mailboxes.java`, `MailStore.java`, `Contacts.java`, `TcpLinks.java`, `OverlayPacket.java` |
| Numbers that can be tuned | `Settings.java`. An app adds its own in a subclass |

One name can mislead: `Contacts` holds devices that can keep mail, not people.

## Rules for changes

- **Nothing here may use `mesh.direct`.** `bash core/build.sh` compiles this directory alone, runs its tests and makes `dist/mesh-core.jar`. The builds of the app start with it.
- **A class or a method is `public` only if an app needs it.** Everything public is a promise that we will have to keep later.
- **A change of the interface and of the messenger goes into one commit.** This is why both are in one repository. The core gets its own repository when somebody outside uses it, or when it needs releases of its own.

## When this becomes an SDK

1. **Now: an interface for ourselves.** The core is built without the messenger, and a second program runs on it.
2. **After version 0.8: an SDK marked "may change".** By then the known changes of the protocol are done, the [field test](../field-test/README.md) has passed, and a small app of another kind has worked without changes in the core.
3. **Version 1.0: a promise.** There is a written specification, two versions of the core understand each other, and somebody outside the project has built something on it.
