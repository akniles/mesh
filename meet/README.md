# Mesh 0.2-dev: a group chat over the internet with a small server

This is an old experiment from December 2026, kept for history. The current app, [Mesh Direct](../mobile/direct/README.md), does not use it: there, devices find each other without a server of our own.

The experiment asked whether two phones in different networks, for example one on mobile data and one on home Wi-Fi, can talk directly if a small server only introduces them. The server is `server.py` here. The Android app is in [mobile/android](../mobile/README.md).

It is a common chat for up to 8 phones with the app open. Everyone who is invited sees the last 60 messages. Use it only with invented messages:

- the server is trusted: it sees IP addresses and who is in a room, and could put a stranger in a room;
- messages do not prove who wrote them, and every participant can read all of them;
- the invitation is only a secret code. It does not show who has entered.

## How it works

1. **The invitation.** One person creates a random 128-bit code and sends it, with the address of the server (`wss://host/meet`), over a channel they trust. The code stays on the phone until the person leaves the room. The room does not depend on IP addresses.
2. **Meeting.** Each phone connects to the server and sends `{"join": …}` with the SHA-256 hash of `mesh/2:` and the code. Whoever has the hash can enter. The server keeps the list of connected phones only in memory. It has no database and stores no messages.
3. **Connecting.** The server tells a new phone who is already there. The new phone offers a direct connection to each of them, and the server passes on the offers and answers. This is WebRTC, the technology browsers use for video calls. All possible addresses are collected first, for up to 6 seconds, and are sent at once. After a change of network the chat has to be opened again.
4. **Finding a way.** WebRTC tries pairs of addresses. To learn its public address, the phone asks a STUN server of Google, which therefore sees the address. Some combinations of networks cannot connect directly. A server that forwards all traffic (TURN) would help, but it was not added: it needs temporary passwords, limits and money for traffic.
5. **Chatting.** Messages go directly between the phones as JSON: `{id, author, name, at, text}`. When a connection opens, a phone sends its whole history, repeated messages are dropped by their id, and new ones are passed on to the others. Messages are sorted by the senders' clocks. There is no confirmation of delivery.

If the server stops, open connections go on, but nobody new can join.

## Trying it

From the root of the repository run `python3 meet/server.py`. It needs the Python library aiohttp 3. In a second terminal run `python3 mobile/tests/internet_test.py`. It needs Playwright and a Chrome that accepts remote control on port 9222. The test checks that two participants go on exchanging data after both have left the server, and that a different room gets nothing. Everything runs on one computer, so this says nothing about real networks.

To build the Android app, run `bash mobile/android/build.sh`. If you want phones to reach the server, put a proxy with TLS in front of `127.0.0.1:18468`, pass on only `/meet`, and limit who can connect and how often. Do not open it to the public.

We planned to measure, on two different networks, how many messages arrive within 30 seconds, counting failed attempts too. There is no result in this repository.

Standards: RFC 8445 (ICE), RFC 8489 (STUN), RFC 8656 (TURN), RFC 8831 (WebRTC Data Channels).
