#!/usr/bin/env bash
# The field test client for Android. messenger/field-test/build.sh sets everything up and calls this.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ANDROID_JAR:?Point ANDROID_JAR at the Android platform android.jar}"
: "${ANDROID_BUILD_TOOLS:?Point ANDROID_BUILD_TOOLS at the SDK build-tools directory}"
: "${ANDROID_DEXER:?Point ANDROID_DEXER at r8.jar, see tools.txt}"
: "${MESH_FIELD_KEYSTORE:?Set the field-test signing keystore path}"
: "${MESH_FIELD_PASS_FILE:?Set the keystore password file path}"
. messenger/build-env.sh
check_field_settings
check_libs
sdk=$ANDROID_BUILD_TOOLS
apk=dist/Mesh-Field-Test-$version.apk
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p "$w"/{dex,classes} dist
unpack_android_libs "$w"
# Separate app ID and storage so testing never replaces the regular installation.
sed -e 's/chat\.mesh\.direct/chat.mesh.direct.field/g' -e 's/Личные чаты/Mesh Field Test/' \
  -e 's/<application /<application android:networkSecurityConfig="@xml\/mesh_field_security" /' \
  "$messenger/AndroidManifest.xml" > "$w/AndroidManifest.xml"
if command -v javac >/dev/null; then compiler=(javac); else compiler=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
"${compiler[@]}" -encoding UTF-8 -source $java_release -target $java_release -Xlint:-options -cp "$ANDROID_JAR:$w/android-libs/*" -d "$w/classes" \
  "${app[@]}" "${android_only[@]}"
python3 - "$w" <<'PY'
from pathlib import Path
import sys, zipfile
w = Path(sys.argv[1])
with zipfile.ZipFile(w / "classes.jar", "w") as out:
    for source in (w / "classes").rglob("*.class"):
        out.write(source, source.relative_to(w / "classes"))
PY
cp -R "$messenger/res" "$w/res"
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
cat > "$w/res/values/mesh_field.xml" <<XML
<resources>
  <string name="mesh_field_endpoint">$(field_url)</string>
  <string name="mesh_field_code">$MESH_FIELD_CODE</string>
</resources>
XML
"$sdk/aapt2" compile --dir "$w/res" -o "$w/res.zip"
"$sdk/aapt2" link --version-code "$version_code" --version-name "$version-field" --replace-version \
  -I "$ANDROID_JAR" --manifest "$w/AndroidManifest.xml" -o "$w/base.apk" "$w/res.zip"
java -Xmx1g -cp "$ANDROID_DEXER" com.android.tools.r8.D8 --lib "$ANDROID_JAR" --min-api "$min_android_api" --output "$w/dex" "$w/classes.jar" "$w"/android-libs/*.jar
write_version "$w/dex"
python3 - "$w" <<'PY'
from pathlib import Path
import sys, zipfile
w = Path(sys.argv[1])
with zipfile.ZipFile(w / "base.apk", "a") as out:
    for part in (w / "dex").iterdir():
        out.write(part, part.name)
    for part in (w / "apk").rglob("*.so"):
        out.write(part, part.relative_to(w / "apk"), compress_type=zipfile.ZIP_DEFLATED)
PY
"$sdk/zipalign" -f 4 "$w/base.apk" "$w/aligned.apk"
"$sdk/apksigner" sign --ks "$MESH_FIELD_KEYSTORE" --ks-pass "file:$MESH_FIELD_PASS_FILE" --out "$apk" "$w/aligned.apk"
"$sdk/apksigner" verify "$apk"
"$sdk/zipalign" -c 4 "$apk"
"$sdk/aapt2" dump badging "$apk" | grep -E '^(package|minSdk|native-code)'
