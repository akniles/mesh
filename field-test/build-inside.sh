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
. field-test/private/config
MESH_FIELD_CA=field-test/private/server.pem
MESH_FIELD_KEYSTORE=field-test/private/android.p12
MESH_FIELD_PASS_FILE=field-test/private/android.pass
ANDROID_JAR=$(echo "$sdk"/platform/*/android.jar)
ANDROID_BUILD_TOOLS=$(echo "$sdk"/tools/*)
ANDROID_DEXER=$downloads/android-dexer.jar
MESH_WINDOWS_JRE=$downloads/windows-java.zip
set +a
bash core/build.sh
for version in "$@"; do
  MESH_VERSION=$version bash mobile/direct/build-field.sh
  MESH_VERSION=$version bash mobile/direct/build-field-windows.sh
done
