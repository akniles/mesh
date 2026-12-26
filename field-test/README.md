# Mesh Android reconnect field test

Use the signed **Mesh Field Test** APK (Android 8+). It installs alongside regular Mesh and starts with a fresh profile.

1. On each phone, enable **Интернет и локальная сеть**, exchange Mesh links, and add each other. Use A↔B and B↔C if testing three phones.
2. On the chat list open **Диагностика теста**. Enter the test code privately supplied by the organizer and tap **Включить**. The rollout build has the collector URL prefilled. The dialog shows the anonymous phone ID.
3. On mobile data, send `baseline` A→B and confirm that B sees it and A sees delivery. Then put **A** on Wi-Fi, preferably a different network from B; send `wifi`. Repeat switching back to mobile data.
4. Put **B** in airplane mode with Wi-Fi off. Send `offline-to-b` from A, wait 10 seconds, bring B back online, and reopen Mesh. Check for one copy on B and a delivery confirmation on A. Repeat with **A** in airplane mode and enqueue `offline-from-a` on A before restoring connectivity.
5. Keep Mesh open during the test. Report the two phone IDs and which step failed. Open Diagnostics again to see upload status. **Выключить** stops collection and discards queued uploads.

The uploader buffers diagnostics in app-private SQLite while offline, then retries HTTPS batches. The collector stores diagnostic timestamps, network type, broker/socket/route transitions, anonymous phone ID, local peer number, delivery and ACK sequence numbers. It does not collect chat contents, profile names, contact links, cryptographic keys or IP addresses in the event store. Logs expire from the collector after seven days. The receiver is diagnostic only; it does not route any Mesh messages.

## Operator

Inspect the last 300 events on the VPS; the phone filter is optional:

```sh
ssh my-vps 'python3 /opt/mesh-field/collector.py tail --db /var/lib/mesh-field/field-logs.sqlite3'
ssh my-vps 'python3 /opt/mesh-field/collector.py tail --db /var/lib/mesh-field/field-logs.sqlite3 --device ABC12345'
```

Compare `QUEUE` and `ACK` for the same message sequence on the sender. `RX` is the receiver's durable save. Same-device monotonic time is the reliable latency clock; device wall clocks can differ. The logged transport is `LAN`, `UDP` or `MAILBOX`. `BROKER_HELLO` means the app had to look for the friend through a public broker; messages never go that way.

For deployment, put the Python 3 collector in `/opt/mesh-field/`, put the service unit in `/etc/systemd/system/`, and create a root-only `/etc/mesh-field.env` containing `MESH_FIELD_CODE` (24+ random URL-safe characters). Install the TLS certificate/key at the credential paths in the unit. The certificate must match the collector host/IP. Start with `systemctl enable --now mesh-field` and only expose TCP 8766. For a trusted existing HTTPS reverse proxy instead, run the collector on loopback without TLS and proxy only `/mesh/logs` and `/mesh/health`. Never publish the code or private TLS key.

Build with `mobile/direct/build-field.sh`. With a private collector CA, pass `MESH_FIELD_CA` (public PEM only), `MESH_FIELD_HOST`, and optionally `MESH_FIELD_PORT`; the build embeds that CA for that host only and prepopulates the address. No user has to install any CA on their phone. Reuse the test signing keystore for updates to this APK.

## Windows

Run **Mesh-Field-Test-Windows-x64.exe** on a 64-bit Windows PC. It's portable and includes its Java runtime. Keep it open, enable internet chat, exchange links with the Android testers, then open **Диагностика теста** and use the same test code. This build uses its own profile in `%LOCALAPPDATA%\MeshFieldTest`. It records network interface/route changes without saving the interface names or addresses. Windows network events are labeled `OTHER` or `OFFLINE`; the app-layer events still distinguish UDP and mailbox delivery. The launcher is unsigned.

Build with `mobile/direct/build-field-windows.sh` using NSIS, the same pinned Windows JRE as the regular desktop build, the public CA PEM, and `MESH_FIELD_URL`. No test code is embedded in the EXE.
