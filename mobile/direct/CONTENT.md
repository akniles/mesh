# Pictures, reactions and groups

This document explains how the app sends anything more than plain text, what it costs, and how a developer can add a new kind of content.

A private chat is two numbered lines of items, one from each person. An item can be a text, a part of a picture, a reaction or a group post. All of them are encrypted, delivered, confirmed and left on mailbox nodes in the same way, so the code that moves items does not look inside. Only `Content.java` knows what an item can hold. Channels are different: see [CHANNELS.md](CHANNELS.md).

## Kinds of items

| Kind | What is inside | What the user sees |
|---|---|---|
| `TEXT` | Up to 500 characters | A message |
| `MEDIA`, header | Picture id, type, size, caption | The picture. Until all parts are here, «картинка загружается, 40%» (picture is loading) |
| `MEDIA`, part | Picture id, position, up to 1,024 bytes | Nothing |
| `REACTION` | Which message, and an emoji. An empty emoji removes the reaction | A counter under the message |
| `GROUP_STATE` | Group id, version, title, and up to 5 members | The group appears in the list when all parts of the member list are here |
| `GROUP_POST` | Group id, number of the author's post in the group, and another item inside | A message in the group |
| `GROUP_LEAVE` | Group id | The creator's app removes this person from the group |

If the app gets a kind it does not know, it keeps the item, confirms it, and shows «Это сообщение видно в новой версии Mesh.» (This message can be seen in a newer version of Mesh). So one unknown item does not stop the ones after it.

### Adding a new kind

For example, voice messages or edited messages. In `Content`: a constant, a method that creates the item, and cases in `write`, `read` and `standsAlone`. In `Chat`: `applyItem`, if the item changes anything besides the chat itself, and `entry`, which decides how it looks. The network code and mailbox nodes stay as they are.

Limits such as 500 characters or 1,024 bytes are part of the protocol. A recipient refuses items that break them, so all versions must use the same values, and they are constants in `Content`. Limits that only the sender applies, such as the size of a picture, are in `Settings`.

## Pictures

The app scales a picture down to 1,280 pixels on its longer side (`mediaMaxSide`) and compresses it to at most 120 KB (`mediaMaxBytes`). It is sent as one header and up to 118 parts. Each part is a separate item, because it has to fit into one network packet. A packet can be at most 4,096 bytes. If the mailbox list and other extra information do not fit next to an item, the app leaves them out and sends the item.

The bytes are stored once, in `media/`. The chat file keeps only the header and the positions of the parts.

What a 120 KB picture costs:

- **Directly:** at least 30 seconds. The app sends one item, waits for the confirmation, and starts the next one no earlier than 250 ms after the previous. This is calculated from the code and has not been measured on devices. Sending several items at once would be faster and would need a change in `Net`.
- **Through mailbox nodes:** the encrypted parts take about 166 KB, so with 5 mailbox nodes the sender uploads about 830 KB. We measured the size of the packets with the code of 0.7.

## Reactions

A reaction is an ordinary item that points at a message by its author and number. The newest reaction of a person to a message replaces the previous one. The counters are calculated when the chat is shown and are not stored.

## Groups

A group is a way to send the same post to many people. The author's app puts the post into its private chat with each member. That is why everything works as in a private chat: encryption, confirmation, mailbox nodes, and the order of one author's posts. Under your own post you see «доставлено 3 из 5» (delivered to 3 of 5). Signal groups are built in a similar way, but there a server does the sending.

- **Members.** Only the creator decides who is in the group. The id of a group is a hash of the creator's id and a random number, so a member list from anyone else does not match the id and is ignored. The list is sent in parts of 5 people with a version number, and is used only when all parts have arrived. An older version is ignored.
- **Leaving.** The app tells the creator, and the creator's app sends the new list to everyone, including the person who left.
- **Members you do not know.** The app exchanges packets with them, but they are not in your list of chats. If one of them writes to you alone, they appear as a request. Unlike a stranger with your public link, they learn that the message has arrived, because your apps are already connected.
- **A post that comes before the member list.** The app keeps it and shows the group when the list is here. Posts from people who turn out not to be members are deleted. At most 32 groups can wait like this, so that nobody can create them without limit.
- **A group from someone you have not accepted** appears only after you accept that person.
- **Cost.** A post in a group of N people costs as much as N − 1 private messages, and each of them may need 5 copies on mailbox nodes. This is why a group is limited to 100 people (`groupMaxMembers`). One 120 KB picture in a full group means about 16 MB of upload even without mailbox nodes.

## Known problems

- **Members cannot be added.** The code can change the member list, but there is no screen for it.
- **Everything depends on the creator.** If the creator is gone for good or leaves, the member list never changes again. Posts still work, and people can still leave.
- **All members see each other's** names and keys. The app also tells them your IP addresses, because it tries to connect to them directly.
- **A picture blocks the chat.** A text written after a picture waits until all parts of the picture are delivered.
- **The chat file is rewritten as a whole** after every change, so long chats get slow. See P2-1 in [ISSUES.md](ISSUES.md).
- **Nothing is deleted.** There is no way to delete a chat, and picture files stay forever.
