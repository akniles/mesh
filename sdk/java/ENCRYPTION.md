# How items are encrypted

This is about version 0.7. There was no external audit.

An item is encrypted twice.

**The outer layer** covers the whole packet: the confirmation, addresses, the list of mailbox nodes. Its key is made from the permanent keys of the two people. Code: `Identity.java`.

**The inner layer** covers the item itself. Every item has its own key, every answer adds a new secret, and used keys are destroyed. This gives two properties:

- whoever steals the keys today cannot read messages recorded from the network before;
- if the thief no longer has access to the device, then after a few messages in both directions they cannot read new ones either.

This is the algorithm Olm, a version of the Double Ratchet that Signal uses. The code comes from the library [vodozemac](https://github.com/matrix-org/vodozemac), written for the messenger Matrix. Our part is in `Ratchet.java`.

## The first message

To write the first message, the app needs two keys of the other person: a permanent key for sessions and a **start key**. Both are in the contact link, and in every packet until the other side answers.

The start key is replaced every week (`startKeyMs`), and the previous one works for one more week. So the messages before the first answer are protected less: whoever steals the keys within these two weeks can read them in a recording. If the start key in a link is already deleted, the message is not lost. The recipient sends a new key, and the sender encrypts the message again.

## If the keys of two devices no longer match

This can happen when one of them has lost data. The recipient's app says which message it could not decrypt, and the sender's app starts with new keys. The message stays with the sender until the recipient has read it.

## Libraries

Versions and hashes are fixed in [libs.txt](libs.txt). If a hash differs, the build stops.

| Library | What for | Licence |
|---|---|---|
| [trixnity-vodozemac](https://gitlab.com/connect2x/trixnity/trixnity) 5.13.0, with vodozemac 0.11.2 inside | Keys that change with every message | Apache 2.0 |
| kotlin-stdlib | The library above needs it | Apache 2.0 |
| [JNA](https://github.com/java-native-access/jna) | Access to DPAPI, only on Windows | Apache 2.0 or LGPL 2.1 |

**Why not Signal's own library.** Its licence is AGPL. The older version in pure Java is under GPL and has not been developed since 2019. Other people's code under such a licence is hard to publish in the App Store.

**What we trust.** vodozemac was audited by [Least Authority](https://matrix.org/media/Least%20Authority%20-%20Matrix%20vodozemac%20Final%20Audit%20Report.pdf) in 2022. The ready-made files for Android and Windows were built by the company connect2x. We have not checked that they match the source code.
