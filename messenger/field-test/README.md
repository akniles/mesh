# Field test: a week with real people

This directory has everything to find out whether the Mesh app works in real life. Ten people write to each other for a week with a special build of the app. The app sends a log to your server, and a report says whether the version can be accepted.

This page is for the organizer. Why the test has these conditions is explained in [ACCEPTANCE.md](../ACCEPTANCE.md#the-field-test-where-the-numbers-come-from).

**What the log contains:** time, device model, mobile operator, numbers of messages, and which devices write to each other. It has no texts, names, links, keys or IP addresses. The server sees the IP address of whoever connects but does not save it.

## People and devices

**You need 10 people for a week. Each of them writes about 15 messages and sends one picture a day to a common group.**

| What | How many | Why |
|---|---|---|
| Android 9 or newer | 8: two on each of four mobile operators | This gives all 10 combinations of operators, including two people on the same one |
| Windows | 2, on home internet | To check the second system |
| Open nodes, explained below | At least 2 of the 10 | Without them messages cannot be kept for people who are offline, and two people on mobile internet may not connect at all |
| Messages | 15 per person per day, for 7 days | A group message is sent to every member separately. 10 people × 105 messages × 9 recipients = 9,450 deliveries: 105 in each direction of each pair. Pictures come on top |

An **open node** is a device that others can connect to from the internet. It can keep encrypted messages for people who are offline. For this it needs a home connection, by Wi-Fi or cable, with a public IP address. On the router, forward port 42188, both TCP and UDP, to this device. Arrange this with two participants before the test starts. In the report such devices have «да» (yes) in the column «узел» (node).

**With fewer people.** The report needs 28 pairs with at least 100 delivered messages in each direction. Eight people make 28 pairs, so two of the ten may drop out. With fewer than eight people some combinations of operators are missing.

**What "nothing was lost" would prove.** If none of 9,450 messages is lost, the real share of lost messages is most likely below about 0.03%. But losses usually come together, in one pair and one network, so it is more honest to count pairs. If none of 45 pairs has a problem, then most likely fewer than 7% of all pairs would have one. To say more you need more people. More messages do not help.

## Preparing

You need a server with Linux, systemd and Python 3.8 or newer, and ssh access to it as root or with `sudo` without a password. On your own computer you need Docker, curl and openssl.

```bash
bash messenger/field-test/setup.sh 203.0.113.7               # the address of your server; once
bash messenger/field-test/server.sh install root@203.0.113.7
bash messenger/field-test/build.sh                           # about 10 minutes, the result is in dist/
```

Then:

1. Copy `messenger/field-test/private/` to a second safe place. It has the key that signs the app. Without it participants cannot update. Git ignores this directory.
2. Open TCP port 8766 on the server.
3. Install version 0.7 on devices of your own and do the [first check](#first-check-with-three-devices) below. Then run `bash messenger/field-test/server.sh report root@203.0.113.7`. The report will say that there is not enough data, but all your devices and messages must be in it. If they are not, do not give the app to anyone yet.
4. Install 0.7.1 over 0.7 and check that the chats are still there.

0.7 and 0.7.1 are built from the same code and differ only in the number. This tests the update itself: the signature, the key that protects the files, and the chats on the disk. To build another version, run `bash messenger/field-test/build.sh 0.8`.

The clients have been built, but nobody has started them on real devices yet, so step 3 matters.

## First check with three devices

Take two phones with different mobile operators and a laptop, and make a private chat for each pair. Use only invented texts.

1. **Local network.** All devices are in one Wi-Fi network, internet use is off. Send five messages from a phone to the laptop. All arrive, in order, and are confirmed.
2. **Internet.** Allow internet use and move the devices to different networks. Send messages in both directions in every pair. In the log look at the way they came: `UDP` is direct, `MAILBOX` is through another device. Count how often a public server was needed (`BROKER_HELLO`).
3. **No connection.** Turn off the network on one phone. Send it five messages from the other one and restart the sender's app. Give the first phone mobile data, and later Wi-Fi. All five messages arrive, each once.
4. **Third device off.** Repeat step 3 while the laptop is switched off. If the laptop was the only device that could keep messages, they arrive only when both phones are online.
5. **Logs.** Export the logs of all devices with «Поделиться логами» (Share logs) and check that there is nothing private in them. Do not publish them.

For every pair write down the conditions, how many messages were sent, how many arrived within 60 seconds after the network was back, how many arrived twice, the time until the first message and the last confirmation, and which numbers never arrived. Count failed attempts too. Messages do not expire after 60 seconds: this is only the time in which you count.

## The week

| Day | What you do |
|---|---|
| 1 | Give people `Mesh-Field-Test-0.7.apk` or `Mesh-Field-Test-0.7-win64.exe`. Send each of them a personal invitation: press «Пригласить друга» (Invite a friend) once for every person, because an invitation works only once. When all of them are in your list, create the common group. In the evening all devices must be in the report |
| 4 | Give 0.7.1 to half of the people, and to the others on the next day |
| 7 | Ask everyone to open the app at the same time for 15 minutes with a good connection. Then run the report |

The code for your server is inside the app, so participants do not have to enter it. Give the files only to participants: whoever extracts the code can send false events. The code does not let anyone read the log.

## Text for the participants

You can send this as it is, or translate it. The app is in Russian, so the buttons are quoted.

> 1. Install the file. Android asks you to allow installation from this source. Windows warns about an unknown publisher: choose «Подробнее» (More info), then «Выполнить в любом случае» (Run anyway).
> 2. Enter your name and tick «Связь через интернет» (Connect over the internet; on Windows «Разрешить связь через интернет»). On Android, press «Разрешить» (Allow) when the app explains work in the background, and go through all the settings it opens. If a card about missing permissions stays on the first screen, tell me.
> 3. I send you an invitation, a message that is only for you. Copy the whole message, press «Добавить из буфера» (Add from clipboard) and write me a word. Then I add you to the common group.
> 4. For a week, write to the common group: about 15 messages and one picture a day. Carry the phone as usual: home, street, underground. Restart it at least once.
> 5. When I send you a new version, install it over the old one. **Do not remove the old one:** your chats would be deleted with it.
> 6. On the last day, open the app at the agreed time for 15 minutes.
>
> The app sends me a log by itself: time, device model, mobile operator, which devices you write to, and whether the messages arrived. It has no texts and no names. You can turn this off in «Диагностика теста» (Test diagnostics).

## The report

```bash
bash messenger/field-test/server.sh report root@203.0.113.7
```

The report is in Russian. It ends with one of three results:

- **«ПРИНЯТО» (accepted).** Nothing was lost, nothing arrived twice, nothing disappeared after restarts and the update, encryption never had to start again, and the logs are complete. What remains is [checked by hand](../ACCEPTANCE.md#what-a-person-checks).
- **«НЕ ПРИНЯТО» (not accepted).** Below it are the devices, pairs and message numbers with a problem. To look for the cause, copy the database with `bash messenger/field-test/server.sh fetch root@203.0.113.7`.
- **«МАЛО ДАННЫХ» (not enough data).** Below it is what is missing. The test goes on.

In the table of devices, «работает в фоне» (works in the background) says «нет» (no) if a phone lacks a permission, so messages may wait until its owner opens the app. Ask this person to press «Разрешить» (Allow) on the first screen. This does not fail the test.

Each row in the table of pairs is one direction. The column «в пути» (on the way) counts messages that did not arrive but are not lost: the recipient may not have been online since they were sent. A message counts as lost when both devices contacted the server at least 15 minutes after it was sent, and it still has not arrived.

Delivery times are exact to a few seconds, because the report corrects the clocks of the devices by the clock of the server.

**To repeat the test**, choose a new name for the database, for example `MESH_FIELD_RUN=second`, and put it before every `server.sh` command, starting with `install`. The old database stays on the server.

## The files

| File | What it does |
|---|---|
| `setup.sh` | Creates the code, the certificate of the server and the signing key |
| `build.sh`, `build-inside.sh`, `Dockerfile` | Build the apps. Versions and hashes of all tools are in [tools.txt](../tools.txt) and [libs.txt](../../sdk/java/libs.txt) |
| `server.sh`, `install.sh`, `mesh-field.service` | Set up the server and get the report from it |
| `collector.py` | Receives events. It saves only events from the list `EVENT`, so a text or an address cannot get into the database by mistake |
| `report.py` | Counts and decides |

The server keeps events for 30 days and at most two million of them. You can change both with options of `collector.py serve`. A device without a connection stores up to 50,000 events.
