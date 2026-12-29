#!/usr/bin/env bash
# The part of build.sh that runs in the container: build-inside.sh <downloads> <version>...
set -euo pipefail
downloads=$1
shift
sdk=$(mktemp -d)
trap 'rm -rf "$sdk"' EXIT
unzip -q "$downloads/android.zip" -d "$sdk/platform"
unzip -q "$downloads/android-build.zip" -d "$sdk/tools"
set -a
. messenger/field-test/private/config
MESH_FIELD_CA=messenger/field-test/private/server.pem
MESH_FIELD_KEYSTORE=messenger/field-test/private/android.p12
MESH_FIELD_PASS_FILE=messenger/field-test/private/android.pass
ANDROID_JAR=$(echo "$sdk"/platform/*/android.jar)
ANDROID_BUILD_TOOLS=$(echo "$sdk"/tools/*)
ANDROID_DEXER=$downloads/android-dexer.jar
MESH_WINDOWS_JRE=$downloads/windows-java.zip
set +a
bash sdk/java/build.sh
for version in "$@"; do
  MESH_VERSION=$version bash messenger/build-field.sh
  MESH_VERSION=$version bash messenger/build-field-windows.sh
done
