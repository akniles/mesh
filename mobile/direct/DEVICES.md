# One person, several devices: a proposal

This document is for whoever decides how Mesh will work on a second device, and for whoever will write it. **Nothing here is built yet.**

## The problem

In version 0.7 a contact is a device. This has three consequences:

- Your phone and your laptop are two different contacts. A friend has to add both and write to both.
- When you buy a new phone, you start from nothing: no contacts, no history.
- When you lose your phone, everything is lost.

Few people will stay with a messenger like that.

## Why we cannot simply copy the files

Every message is encrypted with its own key, and the key is destroyed after use (see [SECURITY.md](SECURITY.md#how-messages-are-encrypted)). Both sides move from key to key in step.

If two devices had the same keys, both would use key 58 for different messages. A friend could read only one of them, and using one key twice weakens the encryption. So each device needs its own keys.

There is a second obstacle. Messages are numbered per pair of contacts: "message 58 from Alice to Bob". If Alice writes from two devices, there are two messages 58. A reaction points at a message by this number, so it would point at the wrong one.

## The solution

**A person is a list of devices. A message is encrypted separately for each of them.** Signal and WhatsApp work like this too. We have most of what it takes: a group post is already sent to each member separately.

### What a friend sees

One contact, as now. When Alice adds a laptop, Bob sees one line in the chat: "Alice has a new device". He does not have to do anything.

### Adding a device

1. On the new phone Alice chooses "I already use Mesh". It shows a QR code.
2. On the old phone she chooses "Add a device", scans the code and confirms.
3. The old phone sends the new one the contacts, the groups and the whole history. Texts come first, pictures follow. If both are on the same Wi-Fi, nothing leaves it.
4. From then on both work, each on its own. Neither needs the other to be online.

A computer shows the same QR code on its screen, and the phone scans it. Two devices without a camera use a text code instead.

### Sending

When Alice writes from her phone, the message goes to:

- each of Bob's devices;
- Alice's other devices, so that they show it too.

With two devices each this makes three copies instead of one. A picture then costs three times as much, which matters on mobile data. The [mailbox nodes](../../core/MAILBOXES.md), the devices of other users that keep mail, store a copy for each device until that device takes it.

### Keeping devices equal

A device can miss something. For example, it was switched off for a month, and mailbox nodes keep mail for 7 days. So Alice's devices compare from time to time: "I have messages up to 412 from the laptop and up to 957 from the phone". What is missing is sent again. This also makes every device a backup of the others.

### Removing a device

On any remaining device Alice chooses "Remove" next to the lost phone. Friends stop encrypting for it as soon as they hear about it. What was on the lost phone stays on it, protected by the phone's own lock.

## Who may change the list of devices

This is the most important decision for security. Whoever can add a device to Alice's list can read everything sent to her from then on.

Every change of the list is signed by a device that is already on it, and friends check the signatures. This leaves one hard case: a thief with Alice's unlocked phone removes her laptop from the list, while Alice removes the phone. Two rules solve it:

- the device that was added earlier wins;
- **a recovery phrase of 12 words wins over any device.** It also brings the account back when all devices are gone.

The 60 digits that friends compare will come from the person's main key and not from the keys of a device. So they stay the same when a device is added.

## What stays impossible

- **Losing the only device without loss.** The recovery phrase brings the account back, so friends who write to Alice reach her again as the same person. The history and the list of contacts are gone if they were nowhere else. An encrypted backup file can fix this later.
- **Hiding how many devices you have.** Friends and mailbox nodes will see it.

## Order of work

| Step | What the user gets | Changes the protocol |
|---|---|---|
| 1. Message ids that do not depend on the device. A contact holds a list of devices, for now with one entry | Nothing visible | Yes |
| 2. Moving to a new phone: the old one hands everything over and stops | Contacts and history survive a new phone | No |
| 3. Several devices at once | Phone and computer together | No, if step 1 is right |
| 4. Recovery phrase and backup file | An account survives the loss of all devices | No |

Step 1 comes first and before many people have the app. Later it would force everyone to start again, as the change from 0.6 to 0.7 did. Step 2 is the smallest one that solves the biggest problem, losing everything with a new phone. Step 3 uses its code: the QR code and the transfer are the same.

## Other ways we considered

| Way | Why not |
|---|---|
| Only move from phone to phone, one device at a time | Good as step 2, but there is still no phone and computer together |
| The phone passes messages on to the computer | The computer is useless when the phone is off. WhatsApp began this way and left it |
| Keep the history on a server | We have no server, and the promise is that nobody keeps your chats |
| Count your phone and laptop as a group of two | A friend would still see two people, and the 60 digits would differ |

## Questions to decide

1. **When do we show the recovery phrase?** Proposal: not at the start, where it scares people away, but after a few days of use, with a reminder until it is written down.
2. **Does a new device get the whole history?** Proposal: yes, always. A choice would only add a question that few people can answer.
3. **How many devices?** Proposal: 5, since every message is multiplied by this number.
