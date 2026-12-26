#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
bash mobile/direct/libs.sh
. mobile/direct/build-env.sh
sources=("${core[@]}" sim/runtime/*.java)
if command -v javac >/dev/null; then
  javac -encoding UTF-8 --release $java_release -cp "$(class_path jvm)" -d "$out" "${sources[@]}"
else
  # Some Java images have the compiler module but no javac launcher or ct.sym.
  java -m jdk.compiler/com.sun.tools.javac.Main -encoding UTF-8 -source $java_release -target $java_release -Xlint:-options -cp "$(class_path jvm)" -d "$out" "${sources[@]}"
fi
entry=MeshRuntime
if [[ "${1:-}" == growth ]]; then entry=MeshGrowth; shift; fi
if [[ "${1:-}" == scale ]]; then entry=MeshScale; shift; fi
if [[ "${1:-}" == steady ]]; then entry=MeshGrowth; shift; set -- --population steady "$@"; fi
if [[ "${1:-}" == load-audit ]]; then entry=MeshLoad; shift; fi
if [[ "${1:-}" == benchmark ]]; then entry=MeshBenchmark; shift; fi
if [[ "${1:-}" == wan ]]; then entry=MeshWan; shift; fi
java -ea -cp "$out:$(class_path jvm)" "mesh.direct.$entry" "$@"
