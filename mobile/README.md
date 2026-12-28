# Mobile apps: the current one and older experiments

The current app is [Mesh Direct](direct/README.md) in `direct`. If you want to use or improve Mesh, go there.

Everything else in this directory is an older experiment, kept for history. These apps cannot talk to Mesh Direct, and nobody develops them.

| Directory | What it was | Platforms |
|---|---|---|
| `android`, `ios` | Version 0.1, December 2026: an open group chat in one Wi-Fi network. Described below | Android, iPhone |
| `android` with [meet](../meet/README.md) | Version 0.2-dev: the same chat over the internet, with a small server that introduces the phones | Android |
| `probe` | A tool that checks whether one device can reach another directly by UDP and TCP, over IPv6 or in a local network. The two people exchange a code. It is not a chat | Android, Windows |

## Version 0.1: chat in a Wi-Fi network

The question was whether phones can pass messages on for each other. Everyone in a room keeps the newest 60 messages and gives them to whoever joins later, even if the author has already left.

> **There is no encryption.** Anyone in the same network can read and forge messages, ask for the history, and see the room codes. A room code is not a password. Use it only in your own Wi-Fi network and with invented messages.

To try it:

1. Open the app on two phones in the same Wi-Fi network and allow it to use the local network. Create a room on one phone and enter its six digits on the other.
2. Send a message and check that the second phone shows it. Close the app on the first phone without leaving the room. Restart the app on the second one.
3. Join the room from a third phone while the first one is still closed. The message should appear once.

The internet is not needed. If the phones do not find each other, check that the router lets devices in the network talk to each other, then open the apps again.

How it works: phones announce themselves in the local network as `Mesh-<room>-<peer>` with the service type `_meshgesh._tcp`, and send each other all their messages as one line of JSON. Messages are sorted by the sender's clock. Deleting, delivery confirmation and work in the background do not exist.

### Building

**Android:** run `bash mobile/android/build.sh` from the root of the repository, on 64-bit Linux. Today the code in this directory is already 0.2-dev, so the result is `dist/Mesh-0.2-dev.apk`. The script expects these in `~/.cache/mesh-sdk`, or in the directory named in `MESH_SDK`: JDK 17 as `jdk`, Android platform 35 as `android-35`, Android build tools 35.0.0 as `android-15`, and the library `org.json:json:20240303` as `json.jar`. It creates a signing key in `~/.config/mesh-signing` if there is none. Keep this key to be able to update the app.

**iPhone:** on a Mac with Xcode and XcodeGen, run `cd mobile/ios && xcodegen generate && open MeshGesh.xcodeproj` and choose your signing team. There is no ready file for iPhones.

## The limit on test code

`python3 budget.py` counts lines of code in `mobile/`, without empty lines and simple comments, and fails if more than 10% of them are tests. All build scripts except those of the field test run it. Files in a directory named `tests` or with `test` or `spec` at the end of their name count as tests, helpers included.
