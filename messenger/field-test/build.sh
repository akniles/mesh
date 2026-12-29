#!/usr/bin/env bash
# Builds the field test clients for Android and Windows into dist/. Needs Docker, curl and messenger/field-test/setup.sh.
#   bash messenger/field-test/build.sh            both versions of the test: 0.7 and the update
#   bash messenger/field-test/build.sh 0.8        any other
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ -f messenger/field-test/private/config ]] || { echo "First run: bash messenger/field-test/setup.sh <server>" >&2; exit 1; }
image=mesh-field-build
downloads=dist/tools
versions=("$@")
(( $# )) || versions=(0.7 0.7.1)

mkdir -p "$downloads"
export MESH_LIBS=$downloads
bash sdk/java/libs.sh
. messenger/build-env.sh
for name in android android-build android-dexer windows-java; do
  read -r hash address <<< "$(tool "$name")"
  file=$downloads/$name.${address##*.}
  if [[ ! -f $file ]]; then
    curl -fsSL --retry 3 -o "$file.part" "$address"
    mv "$file.part" "$file"
  fi
  check_file "$hash" "$file"
done

docker build -q --platform linux/amd64 -t "$image" messenger/field-test
docker run --rm --platform linux/amd64 --network none --user "$(id -u):$(id -g)" -e HOME=/tmp -e MESH_LIBS="$downloads" \
  -v "$PWD:/mesh" -w /mesh "$image" bash messenger/field-test/build-inside.sh "$downloads" "${versions[@]}"
ls -l dist/Mesh-Field-Test-*
