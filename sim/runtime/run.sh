#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sources=(mobile/direct/{Identity,Chat,Net,Broker}.java sim/runtime/MeshRuntime.java)
if command -v javac >/dev/null; then
  javac -encoding UTF-8 --release 8 -d "$out" "${sources[@]}"
else
  # Some Java images have the compiler module but no javac launcher or ct.sym.
  java -m jdk.compiler/com.sun.tools.javac.Main -encoding UTF-8 -source 8 -target 8 -Xlint:-options -d "$out" "${sources[@]}"
fi
java -ea -cp "$out" mesh.direct.MeshRuntime "$@"
