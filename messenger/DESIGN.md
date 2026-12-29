# How Mesh Direct works

This is an overview for a developer who opens the code for the first time: how one message travels, which file does what, what is stored on disk, and what we want to try next. Each part has its own document with details.

## The way of one message

Alice writes to Bob.

1. **Saved.** Alice's app adds the message to the chat file on her disk. It now has a number: messages from Alice to Bob are numbered 1, 2, 3 and so on, and messages from Bob to Alice have their own numbers. The screen shows «в очереди» (queued).
2. **Encrypted.** The app encrypts the message with a key that is used once. It then puts it into a packet with some service information and encrypts the whole packet again. See [SECURITY.md](SECURITY.md).
3. **Sent directly, if possible.** If the two devices can reach each other, the packet goes over UDP. In a local network they find each other by broadcast. Over the internet they first need each other's current address. See [RENDEZVOUS.md](../sdk/java/RENDEZVOUS.md).
4. **Left with others, if not.** Bob has several mailbox nodes: devices of other Mesh users that keep encrypted packets for him. Alice leaves a copy with each of them, and Bob collects it when he is online. See [MAILBOXES.md](../sdk/java/MAILBOXES.md).
5. **Received.** Bob's app decrypts the message, saves it, and only then confirms it. A confirmation is the number of the last message received without gaps. It is part of every packet Bob sends to Alice.
6. **Confirmed.** Alice's app shows «доставлено» (delivered). This means that Bob's device has saved the message. It does not mean that Bob has read it.

Alice's app repeats the message until it is confirmed, so a lost packet does no harm. If only the confirmation was lost, Bob receives the message twice, shows it once and confirms it again.

Pictures, reactions and group posts travel in the same way, as numbered items of a private chat: see [CONTENT.md](CONTENT.md). Channels work differently: see [CHANNELS.md](CHANNELS.md).

## The code

The app has two parts. **The [SDK](../sdk/java/README.md)**, also called the core, delivers numbered items between devices: steps 2 to 5 above. It does not know that they are messages. **The messenger**, in this directory, is everything else. The SDK never uses the code of the messenger.

Android and Windows share the core and most of the messenger. Only the screens, the key storage and the log for the field test differ. `Phone.java` is the Android screen, `Desktop.java` is the Windows one. The files of the core are listed in [its README](../sdk/java/README.md#the-files).

| Part | Files |
|---|---|
| Chats, their history, who may write to us, what the screens show | `Chat.java` |
| The key of the files, kept by the system | `AndroidKeys.java`, `WindowsKeys.java` |
| Pictures, reactions, groups | `Content.java`, `MediaFiles.java`, `Groups.java` |
| Channels | `Channels.java`, `ChannelStore.java` |
| Work in the background on Android, and the permissions for it | `Background.java`, `BackgroundRights.java` |
| Words that both screens use | `Texts.java` |
| Numbers of the messenger that can be tuned | `ChatSettings.java` |
| Exporting the log | `Logs.java` on Android, `Desktop.java` on Windows |
| Sending the log in the field test build | `FieldLogs.java`, `DesktopField.java` |

**On Android** the app lives in `Background.java`, a service with a permanent notification. It keeps connections open while the screen is off, starts after a reboot, and is woken from deep sleep by an alarm about every 9 minutes. A notification about new messages says from whom and how many, without the text.

## Files on the device

Every file except the settings and the field test log is encrypted.

| File | Content |
|---|---|
| `vault.key` | The key of all other files, itself encrypted by Android or Windows |
| `profile` | Your key, name, and the secret code in your public link |
| `invites` | Codes of your personal invitations, and who has used them |
| `<id>.chat` | History with one person. Belongs to the messenger |
| `<id>.peer` | Who this device is, what we let it do, and the encryption keys we share with it. Belongs to the core |
| `outbox/` | Encrypted messages that are not confirmed yet. A repeated message is sent as exactly the same bytes |
| `group-<id>`, `channel-<id>` | A group or a channel |
| `media/` | Pictures |
| `mailboxes-v1`, `channels-hosted-v1` | Known mailbox nodes, and what this device keeps for other people |
| `events.log` | The log |
| `mesh.properties` | Your changes to `Settings.java` and `ChatSettings.java`, one `name=value` per line. You create it yourself |

A file is first written under a temporary name and then renamed, so a crash leaves either the old version or the new one.

`mesh.properties` is mainly for desktop tests. On Android the directory is private to the app, so you would need root to put the file there. A wrong name or value is logged as `SETTINGS_ERROR`, and then all settings keep their defaults.

## The log

`p1`, `p2` are people. The numbers belong to one device and can change after a restart. `#57` is the number of a message.

| Event | Meaning |
|---|---|
| `QUEUE p1 #57` | Saved by the sender |
| `RX p1 #57 UDP` | Received and saved by the recipient, and the way it came: `LAN`, `UDP`, `MAILBOX` or `BROKER` |
| `ACK p1 #57 UDP` | The sender got the confirmation, and the way the confirmation came. The message itself may have gone another way |
| `PATH p1 ...` | How the app reaches this person now: `DIRECT`, `MAILBOX` (through mailbox nodes), `SEARCHING`, `SEARCHING_LOCALLY` (only in the local network) |
| `INVITE_CREATED`, `INVITE_USED` | A personal invitation was made, or somebody came with it |
| `ADD p1`, `ACCEPT p1`, `BLOCK p1` | A person appeared (`request`: by the public link; `hidden`: as a member of a group), was accepted, was blocked |
| `REQUEST_DROPPED`, `REQUESTS_REJECTED`, `LINK_REPLACED` | The oldest request made room for a new one; all requests were rejected; the public link was replaced |
| `NETWORK WIFI` | The network of the device changed: `WIFI`, `CELL`, `OTHER`, `OFFLINE`; `DESKTOP` in the ordinary Windows build |

`LAN` means only that the packet came as a broadcast. Direct packets inside a local network are logged as `UDP`. Other events are listed in [MAILBOXES.md](../sdk/java/MAILBOXES.md#log-events) and [RENDEZVOUS.md](../sdk/java/RENDEZVOUS.md#log-events).

## What we want to try next

None of this exists in the app. The largest gap in the messenger is **one person with several devices**. It belongs here and not in the protocol: the protocol knows devices, and a person is a list of them. Every message is then encrypted separately for each device.

1. **Finding a lost friend through a common friend.** Alice and Bob have lost each other's addresses, but both are connected to Carol. Carol could pass on their new addresses, encrypted and valid for a short time. If all connections are lost at once, this does not help.
2. **Passing messages live through a third device.** If Alice and Bob cannot connect directly, a device that is online could forward their encrypted packets at once, without storing them. Its answer must not count as delivery. Size, rate and number of hops need limits. Such a device would also learn who writes to whom, and we would like to hide this.
3. **A larger network.** With many devices, each one can keep contact with only a few others. After tests on three real devices we want to compare two ways: a device stays in touch with every device it knows, or only with a short list of neighbours, as in the published algorithm HyParView. We need to measure what these connections cost and what they reveal.
