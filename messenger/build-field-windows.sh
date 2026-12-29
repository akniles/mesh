#!/usr/bin/env bash
# The field test client for Windows. messenger/field-test/build.sh sets everything up and calls this.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${MESH_WINDOWS_JRE:?Point to the pinned Windows x64 Azul JRE zip}"
. messenger/build-env.sh
check_field_settings
check_libs
check_file "$(tool windows-java | cut -d" " -f1)" "$MESH_WINDOWS_JRE"
exe=dist/Mesh-Field-Test-$version-win64.exe
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p "$w/classes" dist
unpack_windows_libs "$w/classes"
if command -v javac >/dev/null; then compiler=(javac --release $java_release)
else compiler=(java -m jdk.compiler/com.sun.tools.javac.Main -source $java_release -target $java_release -Xlint:-options)
fi
"${compiler[@]}" -encoding UTF-8 -cp "$w/classes" -d "$w/classes" "${app[@]}" "${desktop_only[@]}"
cp "$MESH_FIELD_CA" "$w/classes/mesh-field-ca.pem"
field_url > "$w/classes/mesh-field-url.txt"
echo "$MESH_FIELD_CODE" > "$w/classes/mesh-field-code.txt"
write_version "$w/classes"
python3 - "$w" "$MESH_WINDOWS_JRE" <<'PY'
import shutil, sys, zipfile
from pathlib import Path, PurePosixPath
w, jre = map(Path, sys.argv[1:])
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
"${MAKENSIS:-makensis}" -V2 -DSRC="$w" -DOUT="$PWD/$exe" "$messenger/portable.nsi"
if [[ -n ${MESH_7Z:-} ]]; then
    "$MESH_7Z" x -y -o"$w/check" "$exe" > /dev/null
    cmp "$w/mesh.jar" "$w/check/\$PLUGINSDIR/mesh.jar"
    diff -qr "$w/runtime" "$w/check/\$PLUGINSDIR/runtime"
fi
echo "$exe"
