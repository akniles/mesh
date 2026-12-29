# What the build scripts of the SDK and of the apps share. Source it from the root of the repository.

java_sdk=sdk/java
libs=${MESH_LIBS:-$HOME/.cache/mesh-sdk/libs}
java_release=8 # the language level of our code; Android and the desktop share it
core=("$java_sdk"/*.java)

# each_lib <use>: "sha256 path file" for every library with this use, or for all if it is empty.
each_lib() {
  local uses hash path
  while read -r uses hash path; do
    if [[ $uses == [a-z]* && ( -z $1 || ",$uses," == *",$1,"* ) ]]; then
      echo "$hash $path $libs/${path##*/}"
    fi
  done < "$java_sdk/libs.txt"
}

# lib_files <use>: one file per line.
lib_files() { each_lib "$1" | cut -d' ' -f3; }

# class_path <use>...: the same, joined for java -cp.
class_path() { for use in "$@"; do lib_files "$use"; done | paste -sd: -; }

sha256() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }

# check_file <sha256> <file>
check_file() {
  local actual
  actual=$(sha256 "$2")
  [[ $actual == "$1" ]] || { echo "$2 has hash $actual, expected $1" >&2; return 1; }
}

check_libs() {
  local expected path file
  each_lib '' | while read -r expected path file; do
    [[ -f $file ]] || { echo "Missing $file. Run: bash $java_sdk/libs.sh" >&2; return 1; }
    check_file "$expected" "$file"
  done
}
