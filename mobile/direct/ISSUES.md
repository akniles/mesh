# Open problems of Mesh Direct 0.7

This is the list of what is broken, missing or unknown, for people who want to help and for those who want to know what they risk. All problems here are open. For each one it says what result would solve it.

- **P0** must be solved before anyone uses Mesh for real messages.
- **P1** is for the next tests with real devices.
- **P2** can come later.

When you solve a problem, add the commit and a result that others can repeat. The requirements F1–F6 mentioned below are in [ACCEPTANCE.md](ACCEPTANCE.md#what-the-app-must-do). Smaller problems of single features are at the end of [MAILBOXES.md](../../core/MAILBOXES.md#known-problems), [CONTENT.md](CONTENT.md#known-problems) and [CHANNELS.md](CHANNELS.md#known-problems).

## P0-1. The app still needs public servers in some cases

If two people have no mailbox nodes yet, or all nodes from a link are gone, the app looks for the other person through public brokers. The default brokers are meant for tests and cannot be used in a release. If only a few devices can be reached from the internet, almost everyone will need a broker. We do not know the real share of such devices. The logic was checked in Docker with imitated NAT ([what was checked](../../core/RENDEZVOUS.md#what-was-checked)), but not in real networks.

**Solved when:** the share of open nodes is measured; in different real networks people can meet by a link and connect again with brokers turned off (`brokers=`), and we know how often this fails; brokers for a release are chosen.

## P0-2. The encryption is not reviewed, and the key storage is not tested

Messages are encrypted with keys that change, people can compare keys, and files are protected by a key of the system ([SECURITY.md](SECURITY.md)). What is missing: an external audit, a way to cancel a stolen key, and tests of Android Keystore and Windows DPAPI on real devices.

**Solved when:** an audit has no critical findings; on phones and on Windows the files can be read after a reboot and an update, and cannot be read on another device.

## P0-3. Spam and visible metadata

A stranger can only write to you with a code from one of your links, gets no answer until you accept them, has limits, and can be blocked ([SECURITY.md](SECURITY.md#strangers)). These problems remain:

- Permanent ids are visible to mailbox nodes and to the networks on the way, so they can see who writes to whom.
- Someone with many keys can fill mailbox nodes with spam.
- Someone with many keys and your public link can push out honest requests. The apps of honest people go on trying, but nobody has measured how long they would have to wait.
- Someone with one of your links can see when your app connects to a public broker.

**Solved when:** it is checked what can be observed on each part of the way; it is shown that filling a node with mail from unknown keys does not stop mail from contacts.

## P1-1. Change of network is not tested on devices

Changing the network on Android and Windows, sleep, lost UDP packets and networks that block broadcast were not tested on devices. The ordinary Windows build does not notice that the network has changed: it tells the core `DESKTOP` once at the start. The field test build does notice.

**Solved when:** F4–F6 pass on real devices in both directions. Cases where no connection was possible, repeated deliveries and the time to recover are listed separately.

## P1-2. No way through a common contact

If two people cannot connect directly, and there are no mailbox nodes and no broker, their common contact cannot pass messages on. The field test build has an old version of this for one step inside a local network (`PeerRelay.java`). The ordinary build does not use it.

**Solved when:** with the direct way from A to B and the broker blocked, a message goes from A to B through C, and C cannot read it. When the direct way is back, nothing arrives twice.

## P1-3. Mail through other devices is not tested on real devices

[Mailbox nodes](../../core/MAILBOXES.md) deliver a message to someone who is never online together with the sender. This was checked only on one computer.

**Solved when:** on real devices A leaves a message on C and switches off; C restarts; B comes online. B has the message once, and A gets the confirmation later. The 7-day limit and a full disk are checked too.

## P1-4. Background work on Android is not tested on phones

The connection lives in a service, `Background`. In deep sleep an alarm wakes it about every 9 minutes (`greetMs`). Android may delay this to about 15 minutes. The app leads the user through the permissions it needs and shows a card while one is missing (`BackgroundRights.java`). Android does not tell an app about the makers' own switches, so there the app can only explain where to look. These screens have not been seen on a phone.

What we know comes from version 0.5, checked on 2026-12-25 on two emulators (Android 14 and 13) in one Wi-Fi network, without internet use:

- messages arrive in both directions while the recipient's screen is off;
- in forced deep sleep, without an exception from battery limits, a message arrived after about 11 seconds and a notification appeared;
- the service starts after a reboot;
- the alarm fired after about 9 minutes.

An emulator does not really sleep, so this does not replace a phone. Use over the internet could not be checked there, because the network blocked the broker's port, 8883.

**Not checked:** real phones, Android 9 and 15, phones of makers that stop background apps (Xiaomi, Samsung and others), battery use, and delivery through mailbox nodes between devices. Searching in a local network while the screen is off may also fail on phones: the app holds the permission to receive such packets (multicast lock) only while its screen is open.

**Solved when:** phones of different makers with Android 9, 13, 14 and 15 lie overnight with the screen off, in different networks and with internet use on, and we know the delay of messages and the battery used per day.

## P1-5. Logs are hard to match between devices

A confirmation can come by another way than the message, and the local names `p1`, `p2` change. The field test build solves this with a common mark for each pair ([how](ACCEPTANCE.md#the-field-test-where-the-numbers-come-from)). The ordinary build does not.

**Solved when:** logs of an ordinary build have a random id of the test run and can be matched without permanent ids, also when messages went in different ways.

## P2-1. Chat files are rewritten as a whole

Every change saves the whole history of the chat again. A file that cannot be read is kept, but there is no way to repair it.

**Solved when:** a long chat, a stop in the middle of saving, and a full disk are checked. A message that was not saved must not be confirmed.

## P2-2. The ordinary build needs tools prepared by hand

`mobile/direct/build.sh` expects a prepared directory with tools and a local signing key. The field test build already does everything in Docker.

**Solved when:** a clean automatic build makes test packages from the fixed versions of all tools and signs them with a one-time key. The key for releases stays outside the repository.
