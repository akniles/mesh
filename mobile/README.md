# Mobile apps

The current app is [Mesh Direct](direct/README.md) in `direct`.

`android` is an older experiment, kept for history: a group chat over the internet with a small server that introduces the phones. The server and the description are in [meet](../meet/README.md). It cannot talk to Mesh Direct, and nobody develops it. Only its icon is still used.

> **It has no encryption.** Use it only with invented messages.

To build it, run `bash mobile/android/build.sh` from the root of the repository, on 64-bit Linux. The result is `dist/Mesh-0.2-dev.apk`. The script expects these in `~/.cache/mesh-sdk`, or in the directory named in `MESH_SDK`: JDK 17 as `jdk`, Android platform 35 as `android-35`, Android build tools 35.0.0 as `android-15`, and the library `org.json:json:20240303` as `json.jar`. It creates a signing key in `~/.config/mesh-signing` if there is none.

## The limit on test code

`python3 budget.py` counts lines of code in `core/` and `mobile/`, without empty lines and simple comments, and fails if more than 10% of them are tests. All build scripts except those of the field test run it. Files in a directory named `tests` or with `test` or `spec` at the end of their name count as tests, helpers included.
