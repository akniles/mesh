#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${MESH_WINDOWS_JRE:?Point to the pinned Windows x64 Azul JRE zip}"
: "${MESH_FIELD_CA:?Point to the public collector CA PEM}"
: "${MESH_FIELD_URL:?Set the HTTPS collector endpoint}"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p "$w/classes" dist
s=mobile/direct
if command -v javac >/dev/null; then compiler=(javac --release 8)
else compiler=(java -m jdk.compiler/com.sun.tools.javac.Main -source 8 -target 8 -Xlint:-options)
fi
"${compiler[@]}" -encoding UTF-8 -d "$w/classes" "$s"/{Chat,Identity,Net,UdpAddress,Broker,Rendezvous,ContactLink,PeerRelay,Contacts,OverlayPacket,MailStore,TcpLinks,Settings,Mailboxes,Content,MediaFiles,Groups,Channels,ChannelStore,Desktop,DesktopField}.java
cp "$MESH_FIELD_CA" "$w/classes/mesh-field-ca.pem"
printf '%s\n' "$MESH_FIELD_URL" > "$w/classes/mesh-field-url.txt"
python3 - "$w" "$MESH_WINDOWS_JRE" <<'PY'
import hashlib, shutil, sys, zipfile
from pathlib import Path, PurePosixPath
w, jre = map(Path, sys.argv[1:])
assert hashlib.sha256(jre.read_bytes()).hexdigest() == '7ac4b62ed405c724dfd5731442f77a655d0bfc8dd3e92921702292280aa75f55'
with zipfile.ZipFile(w / 'mesh.jar', 'w', compression=zipfile.ZIP_DEFLATED) as out:
    out.writestr('META-INF/MANIFEST.MF', 'Manifest-Version: 1.0\nMain-Class: mesh.direct.Desktop\n\n')
    for f in (w / 'classes').rglob('*'):
        if f.is_file(): out.write(f, f.relative_to(w / 'classes'))
with zipfile.ZipFile(jre) as src:
    for name in src.namelist():
        if name.endswith('/'): continue
        parts = PurePosixPath(name).parts[1:]
        assert parts and all(p not in {'..', '.'} for p in parts)
        output = w.joinpath('runtime', *parts)
        output.parent.mkdir(parents=True, exist_ok=True)
        with src.open(name) as a, output.open('wb') as b: shutil.copyfileobj(a, b)
PY
"${MAKENSIS:-makensis}" -V2 -DSRC="$w" -DOUT="$PWD/dist/Mesh-Field-Test-Windows-x64.exe" "$s/portable.nsi"
cp "$w/mesh.jar" dist/Mesh-Field-Test-Desktop.jar
if [[ -n ${MESH_7Z:-} ]]; then
    "$MESH_7Z" x -y -o"$w/check" dist/Mesh-Field-Test-Windows-x64.exe > /dev/null
    cmp "$w/mesh.jar" "$w/check/\$PLUGINSDIR/mesh.jar"
    diff -qr "$w/runtime" "$w/check/\$PLUGINSDIR/runtime"
fi
sha256sum dist/Mesh-Field-Test-Windows-x64.exe
