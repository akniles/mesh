# Mesh

Mesh is a chat app for Android and Windows that has no servers of its own. A message goes straight from your device to your friend's device. If your friend is offline, the devices of a few other Mesh users keep the encrypted message and hand it over later.

An ordinary messenger sends every message through servers that one company owns and pays for. The company can close them, a state can block them, and more users mean higher costs, so the company needs subscriptions or ads. Mesh is an open, non-profit project that tries to find out whether a messenger can work without such servers.

> **Mesh is a prototype. Use it only for test messages.**
> Nobody outside the project has checked its security. The current version, 0.7, has not been run on real phones or Windows computers yet.

## What works

These parts are written. They were checked only on a developer's computer, with several copies of the app talking to each other.

- Private chats, groups of up to 100 people, and channels where one author writes for up to 10,000 readers.
- Text, pictures and emoji reactions.
- Two ways to connect: inside one local network without internet, or over the internet.
- Delivery when the two people are never online at the same time.
- Encryption of private chats and groups with keys that change with every message. Channels are not encrypted: anyone with the link can read them.
- No phone number and no sign-up. You send a friend an invitation, and they write to you.

## What does not work, or is not known

- **Real networks.** We do not know how well devices find each other on real mobile and home networks. A [field test](messenger/field-test/README.md) with ten people is prepared to measure it.
- **Enough helpers.** Only a device that can be reached from the internet can keep messages for others. Nobody has measured how many such devices there are.
- **Full independence from servers.** When two devices cannot find each other in any other way, the app uses two public servers run by other organisations. Only the information needed to connect goes through them, never messages. These servers are meant for tests and must be replaced before a release.
- **Hiding who talks to whom.** The text is encrypted, but the devices that keep your messages, and the networks you use, can see who writes to whom and when. [SECURITY.md](messenger/SECURITY.md) lists what each of them sees.
- **iPhone, voice and video calls, backups.** None of these exist in the current app.
- **One person with several devices.** Your phone and your computer are two different contacts, and a new phone starts from nothing.

The full list with priorities is in [ISSUES.md](messenger/ISSUES.md).

## How to try it

There is no ready file to download. You have to build the app yourself. [The app's README](messenger/README.md) explains how to build it and how two people start a chat. The screens of the app are in Russian.

## What is in this repository

The project has three parts. Each uses only the ones above it.

| Directory | What it is |
|---|---|
| [protocol](protocol/README.md) | What a network without servers must guarantee, as a problem on a graph. Later also the algorithm and its proof. Start here to understand the project |
| [sdk](sdk/README.md) | The code that runs the protocol on a device: connections, encryption, packets. Any app can use it. Today it is an older version in Java, and we plan a new one in Rust |
| [messenger](messenger/README.md) | The app, called Mesh Direct: chats, groups, channels, screens. How it works is in [DESIGN.md](messenger/DESIGN.md). A [test with real people](messenger/field-test/README.md) is prepared |
| `docs` | The website, [akniles.github.io/mesh](https://akniles.github.io/mesh/), with an [illustration of the idea](https://akniles.github.io/mesh/how.html). [Photo credits](docs/PHOTOS.md) |

## How to help

[ISSUES.md](messenger/ISSUES.md) lists open problems and says for each one what result would solve it. The most useful things now are tests on real phones and a review of the security design. Do not publish real contacts, messages or logs.

The repository has no licence file yet, so it does not formally give anyone the right to reuse the code.

Similar projects: [Briar](https://briarproject.org/), [bitchat](https://github.com/permissionlesstech/bitchat), [LXMF](https://github.com/markqvist/LXMF).
