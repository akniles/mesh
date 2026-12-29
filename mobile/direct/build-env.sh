# What all build scripts share. Source it from the root of the repository.

direct=mobile/direct
libs=${MESH_LIBS:-$HOME/.cache/mesh-sdk/libs}
manifest=$direct/AndroidManifest.xml
min_android_api=$(sed -n 's/.*minSdkVersion="\([0-9]*\)".*/\1/p' "$manifest")
# The manifest holds the version of the next release; MESH_VERSION builds another one from the same code.
version=${MESH_VERSION:-$(sed -n 's/.*versionName="\([^"]*\)".*/\1/p' "$manifest")}
version_code=$(IFS=. read -r major minor patch <<< "$version"; echo $((major * 10000 + minor * 100 + ${patch:-0}))) # Android updates only to a greater one
java_release=8 # the language level of our code; Android and the desktop share it
windows_native=win32-x86-64 # as the libraries name the directory with their Windows code

android_only=("$direct"/{Phone,Background,BackgroundRights,AndroidKeys,Logs,FieldLogs}.java)
desktop_only=("$direct"/{Desktop,DesktopField,WindowsKeys}.java)

# The protocol. It knows nothing of the messenger, see core/README.md; the simulator runs it alone.
core=(core/*.java)

# What the Android and the Windows app share.
app=("${core[@]}")
for file in "$direct"/*.java; do
  case " ${android_only[*]} ${desktop_only[*]} " in
    *" $file "*) ;;
    *) app+=("$file") ;;
  esac
done

# each_lib <use>: "sha256 path file" for every library with this use, or for all if it is empty.
each_lib() {
  local uses hash path
  while read -r uses hash path; do
    if [[ $uses == [a-z]* && ( -z $1 || ",$uses," == *",$1,"* ) ]]; then
      echo "$hash $path $libs/${path##*/}"
    fi
  done < "$direct/libs.txt"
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

# tool <name>: "sha256 address" from tools.txt.
tool() { awk -v name="$1" '$1 == name { print $2, $3 }' "$direct/tools.txt"; }

# write_version <dir>: for BuildInfo.java.
write_version() { echo "$version" > "$1/mesh-version.txt"; }

check_libs() {
  local expected path file
  each_lib '' | while read -r expected path file; do
    [[ -f $file ]] || { echo "Missing $file. Run: bash $direct/libs.sh" >&2; return 1; }
    check_file "$expected" "$file"
  done
}

# unpack_windows_libs <classes>: adds the libraries to what becomes mesh.jar, without code for other systems.
unpack_windows_libs() {
  local file
  for file in $(lib_files jvm) $(lib_files windows); do
    unzip -qo "$file" -d "$1"
  done
  find "$1/natives" "$1/com/sun/jna" -mindepth 1 -maxdepth 1 -type d -name '*-*' ! -name "$windows_native" -exec rm -r {} +
  rm -rf "$1"/META-INF/{MANIFEST.MF,versions,maven} # the licences stay
}

# unpack_android_libs <dir>: <dir>/android-libs/*.jar for the compiler and d8, <dir>/apk/lib/<abi>/*.so for the package.
unpack_android_libs() {
  local file name
  mkdir -p "$1/android-libs" "$1/apk/lib" "$1/aar"
  cp $(lib_files android) "$1/android-libs/"
  for file in $(lib_files android-package); do
    name=$(basename "$file" .aar)
    unzip -qo "$file" -d "$1/aar/$name"
    cp "$1/aar/$name/classes.jar" "$1/android-libs/$name.jar"
    [[ ! -d $1/aar/$name/jni ]] || cp -R "$1/aar/$name/jni/." "$1/apk/lib/"
  done
}

# ---- Field test (field-test/README.md) ----

check_field_settings() {
  : "${MESH_FIELD_HOST:?Set the host name or IP of the log collector}"
  : "${MESH_FIELD_PORT:?Set the port of the log collector}"
  : "${MESH_FIELD_CODE:?Set the code the collector accepts}"
  : "${MESH_FIELD_CA:?Point to the public certificate of the collector, PEM}"
  [[ $MESH_FIELD_HOST =~ ^[a-zA-Z0-9.-]+$ ]] || { echo "Bad MESH_FIELD_HOST" >&2; return 1; }
  [[ $MESH_FIELD_PORT =~ ^[0-9]{1,5}$ ]] || { echo "Bad MESH_FIELD_PORT" >&2; return 1; }
  [[ $MESH_FIELD_CODE =~ ^[A-Za-z0-9_-]{24,128}$ ]] || { echo "Bad MESH_FIELD_CODE" >&2; return 1; }
}

field_url() { echo "https://$MESH_FIELD_HOST:$MESH_FIELD_PORT/mesh/logs"; }
