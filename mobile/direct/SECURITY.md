# Security: what is protected, and from whom

This document is for anyone who asks "who can read my messages, and what else can they learn?", and for people who want to review the design. It describes version 0.7.

> **There was no external audit.** Until there is one, do not promise anyone that Mesh is safe. What still has to be checked on real devices is in [ACCEPTANCE.md](ACCEPTANCE.md).

## Who can see what

"Id" means the permanent number of a user, a hash of their public key. It is not a name, but it stays the same for as long as the profile exists.

| Who | What they can learn |
|---|---|
| Internet provider, mobile operator, owner of a Wi-Fi network | IP addresses, time and size of packets, and the ids of the sender and the recipient. Posts in channels. Not the text of private chats and groups |
| Anyone in the same local network | The same. A device looks for its contacts by broadcast, so everyone in the network can see its id and the ids of its contacts |
| A mailbox node, a device that keeps mail for you | Who writes to you, when, how many messages and of what size; your IP address and the senders' addresses; when you are online. Not the text |
| A device that stores a channel | The posts, the author's id, and the IP address and reading times of each reader. Not the readers' ids |
| The owner of a broker, a public server used as the last way to find someone | Your IP address, when you connect, and about how many contacts you have. See [RENDEZVOUS.md](../../core/RENDEZVOUS.md#what-the-broker-sees) |
| Your contacts and the members of your groups | Your name, your IP address, the addresses of your mailbox nodes, and when your device is online |
| Someone who recorded your traffic and steals your keys today | Nothing from old messages. But the history on the stolen device is there, if it is unlocked |
| Someone who replaced your invitation on its way | Everything, as long as you have not compared keys |
| Someone who used your personal invitation before your friend | They become your contact and see what contacts see. Your friend cannot get in, so you can notice it |
| A stranger with your public link | The addresses of your mailbox nodes, and when your app connects to a public broker. Not whether you have received their request. Your own address only if your device is your only mailbox node |
| A stranger without a link | Nothing. Packets from them are ignored |
| A thief with a switched-off phone or a disk | Encrypted files |

The first two rows are a weak point of the design. Every packet has the ids in the open, because a mailbox node must know for whom it keeps mail. Connections to mailbox nodes are signed but not encrypted once more.

**Mesh does not protect you** from a program that runs on the same computer under the same user, from a phone that somebody has taken over, or from a contact who shows your chat to others.

## How messages are encrypted

A message is encrypted twice.

**The outer layer** covers the whole packet: the confirmation, addresses, the list of mailbox nodes. Its key is made from the permanent keys of the two people. Code: `Identity.java`.

**The inner layer** covers the message itself. Every message has its own key, every answer adds a new secret, and used keys are destroyed. This gives two properties:

- whoever steals the keys today cannot read messages recorded from the network before;
- if the thief no longer has access to the device, then after a few messages in both directions they cannot read new ones either.

This is the algorithm Olm, a version of the Double Ratchet that Signal uses. The code comes from the library [vodozemac](https://github.com/matrix-org/vodozemac), written for the messenger Matrix. Our part is in `Ratchet.java`.

A group post is sent to every member as a separate private message, so groups are encrypted in the same way. **Channels are not encrypted**: anyone with the link can read them.

### The first message

To write the first message, the app needs two keys of the other person: a permanent key for sessions and a **start key**. Both are in the contact link, and in every packet until the other side answers.

The start key is replaced every week (`startKeyMs`), and the previous one works for one more week. So the messages before the first answer are protected less: whoever steals the keys within these two weeks can read them in a recording. If the start key in a link is already deleted, the message is not lost. The recipient sends a new key, and the sender encrypts the message again.

### If the keys of two devices no longer match

This can happen when one of them has lost data. The recipient's app says which message it could not decrypt, and the sender's app starts with new keys. The message stays with the sender until the recipient has read it.

## Comparing keys

«Сверить ключи» (Compare keys) in a private chat shows 60 digits. Both people see the same digits if nobody replaced the invitation or link on its way. Compare them when you meet or by phone, not in the same chat. Then press «Совпадает» (They match), and a ✓ appears next to the name.

The digits appear only after the first answer. From then on the key of a contact cannot change. A person with a new phone is a new contact. If the name is the same as that of a contact you already have, the app warns you.

## Strangers

A packet from someone you do not know is ignored unless it has a code from one of your links. There are two kinds of links.

**A personal invitation,** «Пригласить друга» (Invite a friend), is for one person. Every invitation has its own code. The first person who comes with it becomes your contact at once, without a request, because you have already agreed by inviting them. After that the code is worthless for everyone else. An unused invitation stops working after 30 days (`inviteMs`), or earlier if you make 64 newer ones (`invitesMax`). There is no button to cancel one.

If somebody intercepts an invitation and uses it first, they become your contact. The chat says «Пришёл по вашему приглашению» (Came by your invitation), but the person in it is not your friend, and your friend cannot get in. Comparing keys shows this.

**The public link,** «Общая ссылка», has one code for everyone and only lets people ask:

- **A request.** You see the person's name. You also see their texts if they could leave them on one of your mailbox nodes. If the link has no mailbox nodes, the request comes without text: «Сообщение придёт, когда вы примете запрос.» (The message will come when you accept the request). Pictures stay hidden until you accept.
- **No answer before you accept.** The app sends such a person nothing: no confirmation, no address, no greeting. They do not learn whether the request has arrived.
- **What they can still learn.** They see the addresses in the link, and they can notice when your app connects to a public broker: see [RENDEZVOUS.md](../../core/RENDEZVOUS.md#what-the-broker-sees).
- **Limits.** At most 32 requests wait at a time (`requestsMax`). A new one pushes out the oldest. The app of the person who was pushed out goes on trying, so they can come back later. Before you accept someone, you get at most 100 items from them (`requestItems`). The rest waits on their side.
- **A leaked link.** When 8 requests are waiting (`requestsSuspicious`), the app offers «Отклонить все и заменить ссылку» (Reject all and replace the link).
- **«Заменить» (Replace)** in the window of the public link changes the code. The old public link stops working for new people. Contacts and personal invitations are not affected.

For everyone, whichever way they came:

- **«Заблокировать» (Block)** stops all exchange with a person, also in common groups. If they did not come by a personal invitation, the public link is replaced too, because they may have it and could come back under another name.
- **Groups from a stranger** appear only after you accept that person.

Mailbox nodes do not know whom you have blocked. Mail from a blocked person lies there until your app collects it and throws it away.

## Files on the device

Everything the app stores is encrypted with AES-256-GCM: keys, chats, pictures and the log. The exceptions are `mesh.properties` with your settings, the log that the field test build prepares for sending, and a log you export with «Поделиться логами» (Share logs). Code: `Vault.java`.

The key for the files is protected by the operating system:

- **Android:** Keystore. On most phones the key never leaves a protected part of the processor. The app does not ask for a PIN or a fingerprint, because it must also store messages that arrive while nobody is using the phone.
- **Windows:** DPAPI. The files cannot be read on another computer or by another user. A program that runs under your user can read them.
- **Other systems**, which are for development only: the key lies next to the files, so there is no protection.

If the system loses the key, the chats are lost. There is no backup yet.

## What was checked

On a computer, with packets lost, repeated and reordered at random, with restarts, and with crashes in the middle of saving. In 1,500 runs every message arrived exactly once and in order. The program that did this is not in the repository, so the runs cannot be repeated from it. Separately:

- the first message by a link, both people starting at once, an expired start key, a lost session;
- mail through a mailbox node when the two people were never online together;
- recorded messages cannot be decrypted with the keys that are on the device now;
- requests, limits, blocking, replacing the link, groups and pictures;
- personal invitations, no answer to strangers in any way (direct, local network, mailbox nodes, copies on contacts), and floods of requests.

**Not checked:** Android Keystore, Windows DPAPI, the screens, also those for invitations and background work, and whether the encryption library works on real devices.

## What is missing

- **An external audit.**
- **A way to cancel a stolen key.** You have to create a new profile and give everyone a new link, and your contacts have to block the old one.
- **Changing the key of the outer layer.** Whoever steals it can see confirmations and addresses in old and new recordings. Not the text.
- **Hiding who writes to whom.** See the table above.
- **Hiding the size.** The size of a packet shows about how long the message is.
- **Protection from quantum computers.** What is recorded today could be decrypted when such computers exist.

## Libraries

Versions and hashes are fixed in [libs.txt](libs.txt). If a hash differs, the build stops.

| Library | What for | Licence |
|---|---|---|
| [trixnity-vodozemac](https://gitlab.com/connect2x/trixnity/trixnity) 5.13.0, with vodozemac 0.11.2 inside | Keys that change with every message | Apache 2.0 |
| kotlin-stdlib | The library above needs it | Apache 2.0 |
| [JNA](https://github.com/java-native-access/jna) | Access to DPAPI, only on Windows | Apache 2.0 or LGPL 2.1 |

**Why not Signal's own library.** Its licence is AGPL. The older version in pure Java is under GPL and has not been developed since 2019. Other people's code under such a licence is hard to publish in the App Store.

**What we trust.** vodozemac was audited by [Least Authority](https://matrix.org/media/Least%20Authority%20-%20Matrix%20vodozemac%20Final%20Audit%20Report.pdf) in 2022. The ready-made files for Android and Windows were built by the company connect2x. We have not checked that they match the source code.
