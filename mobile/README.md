Current client: [Mesh Direct 0.4](direct/README.md). The experiments below are separate and incompatible with Direct.

# Mesh 0.1 · field prototype

Use only a trusted LAN and disposable messages. Anyone with network access can read or forge messages, request history or advertise a room. Codes are visible over Bonjour and are not passwords. Use a private router with client isolation off. Not for emergency communications.

1. Open Mesh in the foreground on two phones on the same Wi-Fi. Allow local network access. Create a room, enter its six digits on the other phone.
2. Send a unique line, confirm the second phone displays it. Close the first app without leaving the room. Restart the second phone's app.
3. Join the room from a third phone while the first stays offline. The line should appear once. No WAN is needed. If discovery stalls, check multicast and client isolation, then reopen the apps.

Devices advertise `_meshgesh._tcp` as `Mesh-<room>-<peer>` and exchange the newest 60 messages in both directions as one LF-delimited JSON snapshot each. The sender clock determines order. No deletion propagation, background sync or delivery receipts. This tests store-and-forward within a group, not arbitrary remote delivery.

## Build

Android: from repo root run `bash mobile/android/build.sh` on Linux x86_64. MESH_SDK defaults to `~/.cache/mesh-sdk`, containing JDK 17 (`jdk`), Android platform 35 (`android-35`), Android build tools 35.0.0 (`android-15`) and Maven org.json:json:20240303 (`json.jar`, JVM test only). Keep `~/.config/mesh-signing` private and backed up to sign updates. Output `dist/Mesh-0.1.apk`.

Apple: on a Mac with Xcode and XcodeGen, run `cd mobile/ios && xcodegen generate && open MeshGesh.xcodeproj`. Select your signing team. TestFlight requires paid membership, a registered bundle identifier and App Store Connect setup. No signed iOS binary is included.

Budget: `python3 budget.py` counts nonblank physical source lines under mobile excluding simple comment lines and vendor/build directories. Files in tests or named *Test, *.spec etc. count against the 10% limit, including helpers there. No landing page LOC. Keep tests focused on communication across peers.
