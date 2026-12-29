# Mesh Direct 0.7

Mesh Direct is the current Mesh app, for Android 9 or newer and 64-bit Windows. This page is for people who want to use the app, build it, or find the right document about it. What Mesh is and why it exists is in the [main README](../../README.md).

> This is a prototype for test messages. There was no external security audit, and 0.7 has not been run on real phones or Windows computers yet. It cannot open chats of version 0.6 or older, and cannot exchange messages with those versions.

## Starting a chat

The screens are in Russian, so the buttons are quoted as you see them.

1. **Enter a name.** The app asks for nothing else. Tick «Связь через интернет» (Connect over the internet; on Windows the first screen says «Разрешить связь через интернет») if you want to write to people outside your local network. It is off by default. Then press «Продолжить» (Continue).
2. **Allow work in the background (Android).** There is no Mesh server that could wake your phone, so the app itself has to stay active. It explains this and leads you through the system settings one by one: notifications, no battery limits, and on some phones, for example Xiaomi or Huawei, one more switch. While something is missing, a card on the first screen reminds you.
3. **Invite a friend.** «Пригласить друга» (Invite a friend) creates a message with a personal invitation. Android shows it, and Windows copies it. Send it to one person, privately.
4. **Your friend adds you.** They copy the whole message and press «Добавить из буфера» (Add from clipboard). The app finds the link in it. Then they write to you. They are your contact at once, and their chat says «Пришёл по вашему приглашению» (Came by your invitation).
5. **Compare keys.** «Сверить ключи» (Compare keys) shows 60 digits. On Android it is in the «⋯» menu of the chat. Compare the digits when you meet or by phone. If they are equal, nobody replaced the invitation on its way.

An invitation works once and for 30 days. Whoever uses it first becomes your contact, so do not post it where others can see it.

**The other kind of link** is for many people, for example for your profile somewhere. «Общая ссылка» (Public link) only lets people ask. They appear in your list with the words «Хочет написать вам» (Wants to write to you), and you press «Принять» (Accept) or «Заблокировать» (Block). Until you accept, they do not learn whether you have received anything.

Other actions:

- «Новая группа» (New group) and «Новый канал» (New channel) are next to the buttons above. You choose the members when you create a group, and there is no screen to add people later.
- To react to a message, hold it on Android, or right-click it on Windows.
- «Заблокировать» (Block) stops everything from a person. «Заменить» or «Заменить ссылку» (Replace link) in the window of the public link makes the old public link useless.
- «Поделиться логами» (Share logs) exports a log of what the app did, for finding errors. It has no message text, names, links, keys or IP addresses.

If internet use is off, both devices must be in the same local network, and the network must let devices see each other. Guest Wi-Fi often does not.

## Which document to read

| Your question | Document |
|---|---|
| How does the app work, and which file does what? | [DESIGN.md](DESIGN.md), start here |
| How does delivery work without the messenger, and can I build another app on it? | [core/README.md](../../core/README.md) |
| Who can see what about me? | [SECURITY.md](SECURITY.md) |
| How do two devices find each other? | [RENDEZVOUS.md](../../core/RENDEZVOUS.md) |
| Who keeps a message while the recipient is offline? | [MAILBOXES.md](../../core/MAILBOXES.md) |
| How do pictures, reactions and groups work? | [CONTENT.md](CONTENT.md) |
| How do channels work, and why 10,000 readers? | [CHANNELS.md](CHANNELS.md) |
| What is broken, missing or unknown? | [ISSUES.md](ISSUES.md) |
| What must a version do before we release it? | [ACCEPTANCE.md](ACCEPTANCE.md) |
| How could one person use several devices? | [DEVICES.md](DEVICES.md), a proposal, not built |

## Running it from source

This is the quickest way to see the desktop app. You do not need Android tools. You need Python 3, `curl`, JDK 17 or newer, and Bash: Linux, macOS or Git Bash on Windows. In macOS start `bash` first, because the script does not work in zsh. Run everything from the root of the repository.

```bash
python3 budget.py
. mobile/direct/build-env.sh
bash mobile/direct/libs.sh
out=$(mktemp -d)
javac -encoding UTF-8 --release $java_release -cp "$(class_path jvm windows)" -d "$out" "${app[@]}" "${desktop_only[@]}" mobile/direct/tests/*.java
java -ea -cp "$out:$(class_path jvm)" mesh.direct.Pair
java -ea -cp "$out:$(class_path jvm)" mesh.direct.Wire
java -cp "$out:$(class_path jvm windows)" mesh.direct.Desktop
```

- `budget.py` counts lines of code in `core/` and `mobile/` and fails if more than 10% of them are tests. This is a rule of the project.
- `libs.sh` downloads the libraries listed in [libs.txt](libs.txt) and checks their hashes.
- `Pair` is a test without a network: chats stay separate, survive a restart, and a repeated packet is not shown twice.
- `Wire` is a test with two clients in one process. One of them is offline while the other writes five messages, then all five must arrive. It sends UDP broadcasts into your local network, so run it only in a network you trust. It was checked on Linux.
- `Desktop` opens the app. It needs a graphical desktop. It keeps its files in `%LOCALAPPDATA%\MeshDirect` on Windows and in `MeshDirect` in your home directory elsewhere. Outside Windows the key that encrypts these files lies next to them, so they are not protected.

## Building the APK and the EXE

There are two builds, and they are separate apps with separate chats.

**The field test build** is the easier one: it runs in Docker and downloads all tools itself. The app sends its log to a server that you name. See [field-test/README.md](../../field-test/README.md).

**The ordinary build** sends no log. It runs on Linux, and you prepare the tools by hand. Run `bash mobile/direct/libs.sh` once, then `bash mobile/direct/build.sh`. The result is `dist/Mesh-Direct.apk` and `dist/Mesh-Direct-win64.exe`. The script expects this in `~/.cache/mesh-sdk/`:

| Path | What to put there |
|---|---|
| `jdk/` | JDK 17 |
| `android-35/android.jar` | From `android` in [tools.txt](tools.txt) |
| `android-15/` | The unpacked `android-build` from tools.txt: `aapt2`, `zipalign`, `apksigner` and their libraries |
| `r8.jar` | `android-dexer` from tools.txt |
| `win.zip` | `windows-java` from tools.txt, not unpacked |
| `nsis/usr/` | The unpacked Debian packages `nsis`, `nsis-common` and `7zip`, so that `nsis/usr/bin/makensis` and `nsis/usr/lib/7zip/7z` exist |

The Android tools exist only for x86-64. On a Mac with an Apple processor, use a container with `--platform linux/amd64`. This was checked on 2026-12-24 in the image `eclipse-temurin:17-jdk`.

The APK must be signed. Create your own test key once:

```bash
k="$HOME/.config/mesh-signing"
( set -euC; umask 077; mkdir -p "$k"; test ! -e "$k/android.p12"
  openssl rand -hex 24 > "$k/pass"
  keytool -genkeypair -alias debug -keystore "$k/android.p12" -storetype PKCS12 -storepass:file "$k/pass" -keyalg RSA -keysize 3072 -validity 3650 -dname CN=MeshTest )
bash mobile/direct/build.sh
```

Keep this key. Android installs an update only if it is signed with the same key, and removing the app deletes your identity and all chats. Do not commit keys, passwords, contact links, profiles or real logs.
