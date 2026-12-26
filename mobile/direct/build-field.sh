#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${ANDROID_JAR:?Point ANDROID_JAR at the Android platform android.jar}"
: "${ANDROID_BUILD_TOOLS:?Point ANDROID_BUILD_TOOLS at the SDK build-tools directory}"
: "${MESH_FIELD_KEYSTORE:?Set the field-test signing keystore path}"
: "${MESH_FIELD_PASS_FILE:?Set the keystore password file path}"
sdk=$ANDROID_BUILD_TOOLS
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p "$w"/{dex,classes} dist
. mobile/direct/build-env.sh
s=$direct
check_libs
unpack_android_libs "$w"
# Separate app ID and storage so testing never replaces the regular installation.
sed -e 's/chat\.mesh\.direct/chat.mesh.direct.field/g' -e 's/Личные чаты/Mesh Field Test/' \
  -e 's/versionName="\([^"]*\)"/versionName="\1-field"/' "$s/AndroidManifest.xml" > "$w/AndroidManifest.xml"
if command -v javac >/dev/null; then compiler=(javac); else compiler=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
"${compiler[@]}" -encoding UTF-8 -source $java_release -target $java_release -Xlint:-options -cp "$ANDROID_JAR:$w/android-libs/*" -d "$w/classes" \
  "${core[@]}" "${android_only[@]}"
python3 - "$w" <<'PY'
from pathlib import Path
import sys, zipfile
w = Path(sys.argv[1])
with zipfile.ZipFile(w / "classes.jar", "w") as out:
    for source in (w / "classes").rglob("*.class"):
        out.write(source, source.relative_to(w / "classes"))
PY
cp -R mobile/android/res "$w/res"
if [[ -n ${MESH_FIELD_CA:-} ]]; then
  : "${MESH_FIELD_HOST:?Set the host matching the collector TLS certificate}"
  [[ $MESH_FIELD_HOST =~ ^[a-zA-Z0-9.-]+$ ]]
  port=${MESH_FIELD_PORT:-8766}
  [[ $port =~ ^[0-9]{1,5}$ ]]
  (( 10#$port >= 1 && 10#$port <= 65535 ))
  mkdir -p "$w/res"/{raw,xml,values}
  cp "$MESH_FIELD_CA" "$w/res/raw/mesh_field_ca.pem"
  cat > "$w/res/xml/mesh_field_security.xml" <<XML
<network-security-config>
  <domain-config cleartextTrafficPermitted="false">
    <domain>$MESH_FIELD_HOST</domain>
    <trust-anchors><certificates src="@raw/mesh_field_ca" /></trust-anchors>
  </domain-config>
</network-security-config>
XML
  printf '<resources><string name="mesh_field_endpoint">https://%s:%s/mesh/logs</string></resources>\n' \
    "$MESH_FIELD_HOST" "$port" > "$w/res/values/mesh_field.xml"
  sed -i 's/<application /<application android:networkSecurityConfig="@xml\/mesh_field_security" /' "$w/AndroidManifest.xml"
fi
"$sdk/aapt2" compile --dir "$w/res" -o "$w/res.zip"
"$sdk/aapt2" link -I "$ANDROID_JAR" --manifest "$w/AndroidManifest.xml" -o "$w/base.apk" "$w/res.zip"
"$sdk/d8" -JXmx512M --lib "$ANDROID_JAR" --min-api "$min_android_api" --output "$w/dex" "$w/classes.jar" "$w"/android-libs/*.jar
python3 - "$w" <<'PY'
from pathlib import Path
import sys, zipfile
w = Path(sys.argv[1])
with zipfile.ZipFile(w / "base.apk", "a") as out:
    for part in (w / "dex").glob("*.dex"):
        out.write(part, part.name)
    for part in (w / "apk").rglob("*.so"):
        out.write(part, part.relative_to(w / "apk"), compress_type=zipfile.ZIP_DEFLATED)
PY
"$sdk/zipalign" -f 4 "$w/base.apk" "$w/aligned.apk"
"$sdk/apksigner" sign --ks "$MESH_FIELD_KEYSTORE" --ks-pass "file:$MESH_FIELD_PASS_FILE" \
  --out dist/Mesh-Field-Test.apk "$w/aligned.apk"
"$sdk/apksigner" verify --verbose dist/Mesh-Field-Test.apk
"$sdk/zipalign" -c 4 dist/Mesh-Field-Test.apk
"$sdk/aapt2" dump badging dist/Mesh-Field-Test.apk | sed -n '1,12p'
