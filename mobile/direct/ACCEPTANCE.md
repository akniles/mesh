# What a version must do before we release it

This document is for whoever changes or releases the app. It answers three questions: what the app must do, how to update it without losing anyone's chats, and how we find out that it works on real devices.

How to check a version on three devices of your own, and how to run the test with ten people, is in [field-test/README.md](../../field-test/README.md). This document explains why the test looks as it does. What the encryption protects is in [SECURITY.md](SECURITY.md).

## What the app must do

`Pair` and `Wire` are the two automatic tests in `tests/`. "By hand" means that a person has to check it.

| | Requirement | How it is checked |
|---|---|---|
| F1 | You enter a name, without a phone number or sign-up. There is one profile per installation. After a restart it is the same | By hand on Android and Windows |
| F2 | «Пригласить друга» (Invite a friend) gives an invitation for one person, «Общая ссылка» (Public link) a link for many. «Добавить из буфера» (Add from clipboard) finds either of them in the copied text. The app reads the clipboard only when you press the button. The same link opens the same chat. Your own link and a damaged one are refused | Partly `Pair`, the rest by hand |
| F3 | Every contact has a separate chat. A message has 1 to 500 characters (UTF-16 units). The history is kept, and unread messages are counted | Partly `Pair`, the rest by hand |
| F4 | A message written without a connection waits on the disk. When there is a way to the recipient, messages arrive in order and each is shown once. «доставлено» (delivered) means that the recipient's device has saved it, not that it was read | `Pair`, `Wire`, then the field test |
| F5 | After installation the app uses only the local network. It uses the internet only after you allow it. After a change of network it finds contacts again without a new link | Partly `Wire`. Changing the mobile operator is not checked |
| F6 | «Поделиться логами» (Share logs) gives a file without texts, names, links, keys and IP addresses. Android asks which app to send it to, Windows shows where the file is | Partly `Pair`, and look through a file by hand |

For F4 the profiles and disks must be intact, and there must be some way between the two people: a direct connection, or mailbox nodes that both can reach in time. If a device loses its data or two networks never connect again, we promise nothing.

Groups, pictures, reactions and channels are described in [CONTENT.md](CONTENT.md) and [CHANNELS.md](CHANNELS.md).

## Keeping history through updates

Every version after 0.7 must open the chats of 0.7 and of all versions since then. The comments in the code refer to these rules.

### Rules for the code

1. **Every file starts with the number of its format**, `FORMAT` in `ProfileFiles.java`, now 2. Format 1 was never released. If you change a format, raise the number and keep the code that reads all earlier ones. An old file is saved in the new format the next time it changes.
2. **Save the profile in the new format first.** Then an old version that is started with new files refuses to open and does no harm.
3. **Never overwrite a file that cannot be read.** The chat is not shown, but its file stays, and a corrected version can read it. New messages for this chat wait at the sender. If it is a group file, posts are kept in the private chats with the members, and those chats go on.
4. **Only add to packets.** New fields go to the end, and new kinds of content get a new number in `Content`. An older version then shows «Это сообщение видно в новой версии Mesh.» (This message can be seen in a newer version) and goes on working.
5. **Never ask to delete chats again.** The question «Удалить и начать заново» (Delete and start again) is only for profiles of 0.6 and older.

### Rules for a release

- **Use the same signing key and the same app id.** With another key Android does not install the update. Removing the app first deletes the chats and the key that encrypts them. Keep the signing key in two places. If it is lost, everybody loses their history.
- **Raise the version** in `AndroidManifest.xml`. The build scripts make the number that Android compares from it.
- **The field test build is a separate app** with its own chats. It can be updated only by a field test build, and the ordinary app only by an ordinary one.

## The field test: where the numbers come from

People simply write to each other, and a program counts. The app sends a log to the organizer's server, and a report compares the logs of the two devices of each pair.

| Condition | How it is counted |
|---|---|
| Nothing is lost on the way | The sender has `QUEUE #57`, and the recipient has no `RX #57`, although both contacted the server at least 15 minutes after it was sent |
| Everything arrives once and in order | A message counts as repeated if `RX` with one number appears twice. The app itself keeps the order: it does not take 58 before 57 |
| Nothing is lost on the device | At every start the app writes how many messages each chat has. Fewer than before, or a missing chat, means lost history. This also covers reboots and updates |
| Chat files can be read | `unreadable=0` at every start |
| Encryption never had to start again | There is no `UNREADABLE`, `SESSION_RESTART` or `KEYS_REFUSED` |
| Both people have the same 60 digits | The mark of a pair is made from these digits. If they differ, the pair has a log from one side only, and the report shows this |
| The file key is in the protected part of the phone | `hardware=true`. `false` does not fail the test, but the report shows the phone model |

Each device has its own names for people, `p1` or `p2`, and they can change after a restart. The logs are matched by the mark of the pair: `PAIR p1 <mark> sent=57 received=40`. It shows the organizer which devices write to each other and how often, so the participants are told about this.

**Gaps in the log.** Events are numbered. If some are missing, the report does not accept the version.

**What the report cannot see.** It cannot notice a text that has changed while the number of messages is right. The `Upgrade` test described below should catch that. It also says nothing about the strength of the encryption, which is a matter for an audit.

### What a person checks

Once, on a Windows PC and two rooted Android emulators. The log does not show these things.

| What | How | Passed if |
|---|---|---|
| No readable text on the disk | Send `mesh-canary-7431`, close the app and search for the word. Windows: `findstr /s /m mesh-canary-7431 *` in `%LOCALAPPDATA%\MeshFieldTest`. Android: `adb shell grep -r mesh-canary-7431 /data/data/chat.mesh.direct.field` | Nothing is found |
| Files on another device | Copy the directory to another Windows user, and from one emulator to the other | The chats do not open |
| Strangers | Come by a personal invitation; by the same one from a third device; by the public link; by the old public link after it was replaced; after being blocked | A contact at once; nothing; a request, and the sender sees no confirmation until it is accepted; nothing; nothing |

## Before each release

The `Upgrade` test described here **does not exist yet**. It must be written before the first version after 0.7.

For every released version the repository will hold the files of two people with an invented history: a chat, a group, a channel, a picture, a message that was not sent yet, and a request without an answer. The test opens them with the new version, compares the history, sends more messages, and checks the case when only one of the two has updated. The released version itself creates these files, and nobody changes them later. If the test fails, the build stops.
