#!/usr/bin/env bash
# Downloads what libs.txt lists and is not here yet. The build scripts do not
# go to the network; they only check the hashes.
set -euo pipefail
cd "$(dirname "$0")/../.."
. mobile/direct/build-env.sh

mkdir -p "$libs"
each_lib '' | while read -r expected path file; do
  if [[ ! -f $file ]]; then
    curl -fsS --retry 3 -o "$file.part" "${MESH_MAVEN:-https://repo1.maven.org/maven2}/$path"
    mv "$file.part" "$file"
  fi
done
check_libs
echo "Libraries are in $libs"
