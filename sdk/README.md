# Mesh SDK

The SDK handles connections and data transfer between devices. The [messenger](../messenger/README.md) handles chats, groups and channels. The [Mesh Protocol](../protocol/README.md) research addresses a separate question: how to keep the underlying network connected as devices leave.

**Today there is only [java](java/README.md)**, the code the messenger works on. It was written before the protocol was defined and does not follow it. It gets no new functions, and it will be deleted when the SDK described below can replace it.

## What we are going to build

It will be written in Rust, so that one code works on Android, iPhone and computers.

| Part | What it does | What it may depend on |
|---|---|---|
| `core` | The algorithm of the protocol, as one function: from the memory of a node and what has arrived to the new memory and the actions. No network, clock or disk | Nothing |
| `runtime` | Everything the function needs on a device: format of packets, keys and encryption, connections (UDP, Bluetooth and others), files | `core` |
| `bindings` | The interface for apps in Kotlin, Swift and other languages | `runtime` |
| `sim` | A simulator of large networks that runs the real `core` | `core` |

**The order of work:** first the algorithm and its proof in `protocol`, then `core` and `sim`, then `runtime` and `bindings`. The code follows the proved algorithm, not the other way round.

## What belongs where

| Protocol | SDK | App |
|---|---|---|
| Which nodes to link with | How to connect two devices, and when it is impossible | – |
| By which way data goes, who stores it and for how long | Format of packets, files on the disk | Meaning of the data, history |
| "Delivered" and "stored" | Order of items, if the app wants it | What the user sees |
| Limits of memory, traffic and computation | How much this device can give now | Settings for the user |
| Identifier of a node | Its keys, encryption, links for inviting | Names, people, a person with several devices |
| A contact: a node learns an identifier | Reading a link | How the link gets to a friend, whom to accept or block |

An app may ask the protocol for more, but only in words that do not come from the app. For example, "one sender, many recipients" and not "a channel".
