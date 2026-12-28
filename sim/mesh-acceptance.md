# Draft: tests for a very large network

**Question.** What would we have to show before we may say that Mesh works for billions of accounts?

**Status.** This is a proposal from December 2026. Nobody has run these tests, and no number here is a result. The targets were written before mailbox nodes existed. For the research on mailbox nodes, the targets in [PROBLEM.md](PROBLEM.md#scorecard) are used instead. This draft is useful as a list of situations that a test must cover. What the app must do today is in [ACCEPTANCE.md](../mobile/direct/ACCEPTANCE.md).

Passing all tests would still say something only about the conditions of the tests.

## 1. What to measure

Three facts must never be mixed up:

- **delivered:** the recipient's device has saved the message, once;
- **confirmed:** the sender's device knows this;
- **stored by another device:** somebody keeps a copy. This proves neither of the first two.

The proposed targets, for short text messages between two people:

| Situation | Count time from | Target |
|---|---|---|
| Both have the app open and already have a working connection | Sending | 95% delivered in 1 s, 99.9% in 5 s |
| Both have the app open and know each other, but have no current address | Sending | 95% in 2 s, 99% in 5 s |
| One of them has moved between Wi-Fi and mobile data | The moment the internet works again | 95% of waiting messages in 5 s, 99% in 15 s |
| Offline or in the background | Sending, and separately the first moment when delivery is possible | No false "delivered", nothing lost within the promised time. Report how many arrive and when |

Rules for honest counting:

- Decide which situation a message belongs to from the conditions of the test, before looking at the result.
- A message for which no way was found counts as a failure. So do refused and expired messages.
- Messages from one outage are not independent. Show the uncertainty for whole runs.
- Compare two versions only on the same messages and the same network events. A version that needs less traffic is better only if it delivers at least as well.
- For delays, report also how many messages missed the limit. Otherwise a version looks fast when it drops the difficult ones.

## 2. Situations to play through

Each one is a script for a few copies of the real app with a controlled clock and network. After each script check what is saved, what the sender believes, how long it took, and how much was sent.

| Situation | What must happen |
|---|---|
| **An old address after a move.** Alice knows Bob's address. Bob moves to another network. A packet with the old address arrives after one with the new address | Alice finds the new address, and an old one never replaces a newer one. Both waiting messages arrive once. Other chats go on. Try it in both directions and with restarts |
| **A lost confirmation.** Bob saves a message, but the confirmation is lost. Both restart | Bob has the message once. Alice does not see "delivered" until a later confirmation comes. Other chats do not wait for this one |
| **People who meet one after another.** Carol gives Bob a message for Alice and disappears. Later only Bob meets Alice | Alice gets the message while Carol is offline. In the opposite order of meetings the message waits or expires, and the app says so |
| **One failure.** There are two independent ways between Alice and Carol, or two copies of a message. One of them fails | The message uses the other one. After some time there are two again. Two failures at once are a different test |
| **A split network.** Two groups lose all connections between them and later connect again | Nobody believes in deliveries that did not happen. Repeats and queues stay limited. After the groups meet, delivery goes on |
| **Full queues.** Many recipients come back at once, or one sender writes very much | Accepted messages are kept for the promised time, or the app reports that they are lost. One busy sender does not stop the others |
| **Mixed identities.** An address now belongs to another person. Old packets are sent again. A stranger keeps an encrypted message | No false delivery, nothing is saved twice, and the stranger can neither read the message nor become a contact |

For three or four devices and two messages, a program can try all orders of events: loss, delay, repeats, one restart, one split. When it finds an error, save the shortest sequence that causes it.

A message can use different links at different times: Alice to Bob now, Bob to Carol an hour later. The [theory of such paths](https://arxiv.org/abs/1012.0009) tells whether delivery was possible at all. Use it to explain failures. Do not use it to leave them out of the result.

## 3. Growth of the network

Before large runs, a design must state how its costs grow. In the lines below, n is the number of devices, and k the number of independent ways that must exist between two devices, for a start 2.

- **Memory.** Each device remembers at most O(k + log n) other devices for finding ways, besides its own contacts and its queue. Look at the largest value, not only the average.
- **Joining, leaving, moving.** Finding a device takes O(log n) requests, and a change touches O(k) neighbours. No step may involve all devices.
- **Length of the way.** O(log n) steps while the network is healthy. Two independent ways do not make a way short: in a ring there are always two, and they can be very long.
- **Time.** If finding a way takes R, each of H steps takes B, and waiting in queues takes at most Q, a message needs at most R + B·H + Q. Without limits on failures there is no limit on time.

An idea that was not built: devices form a ring, and each keeps links to three neighbours on both sides. Then the ring stays connected if fewer than six devices fail, because a gap needs three failures in a row, and one gap does not break a ring. The difficult part is that all devices must agree on one ring while they come and go.

Then run the real app with 100, 1,000 and 10,000 devices, with the same number of messages and changes per device. The simulator now allows 2,000. Report the busiest device and the traffic of idle devices too. Include networks that are bad on purpose: chains, rings, separate regions, people with very many contacts, everyone coming back at once. Keep some random runs aside and use them only for the final check.

## 4. What billions of accounts would mean

An example for planning, not a forecast. Of 8 billion accounts, 800 million are active each day, and 400 million at the same time. At 20 messages a day per active user this is about 185,000 messages per second on average, and 926,000 at a peak five times higher. If 40 million devices come back within a minute after an outage, this is about 667,000 per second, before any repeats. Keeping connections alive with only 100 bytes per device every 30 seconds is 1.33 GB per second for everybody together.

For everything that many devices share, measure how much one unit can do, how it behaves when others fail, and whether doubling the units doubles the capacity. Multiplying the result of one computer is not enough.

Finally, test real phones: different operators, countries and kinds of NAT, IPv4 and IPv6, with the app open, in the background, closed, and in [deep sleep](https://developer.android.com/training/monitoring-device-state/doze-standby). Include pairs that cannot connect directly at all. Measure separately the time for finding an address, waiting for a repeat, waiting on another device, sending and saving. Otherwise one cannot see whether slow delivery comes from a slow network or from waiting.
