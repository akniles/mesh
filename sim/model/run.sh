#!/usr/bin/env bash
# Usage: bash sim/model/run.sh [--nodes 200] [--rounds 720] [--seed 1] ...
# Needs a JDK 17+, or Docker.
set -euo pipefail
cd "$(dirname "$0")/../.."
if javac -version >/dev/null 2>&1; then
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  javac -encoding UTF-8 -d "$out" sim/model/*.java
  java -Xmx10g -cp "$out" mesh.model.Model "$@"
else
  docker run --rm -v "$PWD":/src -w /src eclipse-temurin:17-jdk bash sim/model/run.sh "$@"
fi
