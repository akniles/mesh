# Channels

A channel has one author and up to 10,000 readers (`channelMaxSubscribers`). This document explains how posts reach the readers without a server, why the limit is 10,000, and what can go wrong. It is for developers.

The code is in `Channels.java` (author and reader) and `ChannelStore.java` (what a device keeps for other people's channels). Names like `channelPollMs` are settings in `ChatSettings.java`.

A group sends every post to each member separately. For 10,000 readers the author's phone would have to upload every post 10,000 times or more. So a channel works the other way round: the author puts a post in a few places, and the readers come and get it.

> **Channels are public.** Posts are signed but not encrypted. Anyone with the link can read them, and so can the devices that store them and the networks they pass through.

Channels were checked only with several clients inside one program, and the simulations do not include them. All costs below are calculated.

## How it works

**Where posts are stored.** The channel's nodes are the author's [mailbox nodes](../sdk/java/MAILBOXES.md): devices of other users that the author's app is connected to anyway. A device accepts a channel only from someone who has chosen it as a mailbox node, and keeps at most 8 channels (`channelsHosted`). Each channel can take up to 2,000 posts and 16 MB. When there is no space, the oldest posts are removed.

**The channel key.** Every channel has its own key, separate from the author's personal key. All posts and the list of nodes are signed with it, and the id of the channel is a hash of its public part. So nobody can forge or change a post, including the devices that store it.

**The link**, `mesh://channel/1/<key>.<title>.<nodes>`, lists the channel's nodes for the first connection. Later a reader gets the current list from any node that answers. Only the author can show the link in the app. Readers can forward the one they received.

**Reading.** The reader's app asks one of the nodes, chosen at random: "give me the posts after number N". The answer has at most 48 KB of posts, the list of nodes, and reaction counters for the latest 20 posts that have reactions. If there were new posts, the app asks again, until it has everything. A new reader gets the latest 200 posts (`channelFirstPosts`).

**How often.** While the channel is on the screen, every 15 seconds. In the background, about every 9 minutes, together with the greeting to the reader's own mailbox nodes. This way the phone's radio wakes up once for both.

**What nodes know about readers.** The app uses a random key made only for this channel. A node sees this key and an IP address. It does not see the reader's personal id or other channels.

**The limit of readers.** A node counts the keys that have asked for the channel in the last 7 days. When there are 10,000, new ones are refused and see «Канал заполнен» (The channel is full). Once a day each reader asks all nodes, so that every node counts them. The author's app also asks and takes one of the places. The number of readers that the author sees does not include the author.

**Reactions.** A reader sends a reaction to all nodes and repeats it once a day, in case a node has lost it. A node keeps one reaction per reader and post and gives out the counters. It accepts at most 8 different emoji per post. Without this limit, fake readers could make the answers very large.

**Pictures** are cut into parts of 1,024 bytes as in [private chats](CONTENT.md#pictures), and each part is a separate post.

## Why 10,000

The nodes belong to ordinary people, and the limit protects them. This is the calculated load for one of five nodes of a channel with 10,000 readers:

| What | Load |
|---|---|
| Requests while there is nothing new | About 4 per second, 1.1 KB each: about 35 kbit/s all the time |
| A long text post, about 1.3 KB with its signature | 2.6 MB of upload |
| A 120 KB picture, about 150 KB with signatures | 300 MB of upload. At 10 Mbit/s this takes about 4 minutes |

With 100,000 readers one picture would cost each node 3 GB, and requests alone about 350 kbit/s.

**A reader** makes about 160 requests a day for each channel, about 180 KB if there is nothing new. This should cost little battery, because the radio wakes up for the mailbox nodes anyway.

**The author** uploads each post five times: about 6.5 KB for a text and 750 KB for a picture.

## Known problems

- **Fake readers.** Keys are free, so anyone can fill a channel with fake readers, and real new ones will be refused. There is no protection.
- **A node can stay silent.** It cannot forge a post, but it can hide new ones. Readers ask different nodes, so one such node only delays posts. If all nodes of the author are hostile, readers get nothing.
- **What can be observed.** A node sees the IP address of a reader and when they read. Someone who reads several channels through the same nodes can be recognised by the address. A node also knows which user is the author of the channel. If the author's own device is an open node, its address and id are in the link.
- **Old links.** If all nodes in a link have changed before a reader connects for the first time, the link does not work, and the reader needs a new one.
- **An author without mailbox nodes** has no link, and nobody sees the channel.
- **A quiet channel disappears.** A node deletes a channel after 30 days without a new post or a change of nodes (`channelTtlMs`), and the author's app does not notice. The old posts come back only if the author restarts the app before posting again.
- **Catching up can pause.** A node ignores a reader who asks twice within 5 seconds (`channelGetGapMs`). If the next request of a long catch-up goes to the same node, the app waits until its next regular request.
- **Local addresses.** Unlike a contact link, a channel link is not checked for local addresses. A hostile link could make the app connect to a device in your home network. It would send only Mesh packets there.
- **Counters differ** a little between nodes, because a reaction may not reach all of them.
- **Nothing can be deleted or corrected** after posting. If you stop following a channel, nodes forget your key after 7 days.
