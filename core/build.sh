#!/usr/bin/env bash
# Builds the core alone into dist/mesh-core.jar and runs its tests.
# If it does not compile here, it needs something of the messenger: see README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
. mobile/direct/build-env.sh
check_libs
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p "$w"/{classes,tests} dist
libraries=$(class_path jvm)
javac -encoding UTF-8 --release $java_release -Xlint:-options -cp "$libraries" -d "$w/classes" "${core[@]}"
javac -encoding UTF-8 --release $java_release -Xlint:-options -cp "$w/classes:$libraries" -d "$w/tests" core/tests/*.java
java -ea -cp "$w/classes:$w/tests:$libraries" mesh.core.NetworkChange
jar cf dist/mesh-core.jar -C "$w/classes" .
echo dist/mesh-core.jar
