#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 budget.py
sdk=${MESH_SDK:-$HOME/.cache/mesh-sdk}
export JAVA_HOME=${JAVA_HOME:-$sdk/jdk}
export PATH="$JAVA_HOME/bin:$PATH"
bt=${BUILD_TOOLS:-$sdk/android-15}
api=${ANDROID_JAR:-$sdk/android-35/android.jar}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
src=mobile/android
mkdir -p dist "$work/classes" "$work/dex"
javac -d "$work/check" -cp "$sdk/json.jar" "$src/Logbook.java" mobile/tests/RelayTest.java
java -ea -cp "$work/check:$sdk/json.jar" chat.mesh.gesh.RelayTest
"$bt/aapt2" compile --dir "$src/res" -o "$work/res.zip"
"$bt/aapt2" link -I "$api" -A "$src/assets" --manifest "$src/AndroidManifest.xml" -o "$work/base.apk" "$work/res.zip"
javac --release 8 -cp "$api" -d "$work/classes" "$src"/*.java
jar cf "$work/source.jar" -C "$work/classes" .
"$bt/d8" --lib "$api" --min-api 26 --output "$work/dex" "$work/source.jar"
jar uf "$work/base.apk" -C "$work/dex" classes.dex
"$bt/zipalign" -f 4 "$work/base.apk" "$work/mesh.apk"
umask 077
keydir=${MESH_KEYS:-$HOME/.config/mesh-signing}
mkdir -p "$keydir"
if [ ! -e "$keydir/android.p12" ]; then
    openssl rand -hex 32 > "$keydir/pass"
    keytool -genkeypair -keyalg RSA -keysize 3072 -validity 10000 -dname 'CN=Mesh Field Prototype' -alias mesh -keystore "$keydir/android.p12" -storepass:file "$keydir/pass"
fi
"$bt/apksigner" sign --ks "$keydir/android.p12" --ks-pass "file:$keydir/pass" --out dist/Mesh-0.2-dev.apk "$work/mesh.apk"
"$bt/apksigner" verify --verbose dist/Mesh-0.2-dev.apk
sha256sum dist/Mesh-0.2-dev.apk
