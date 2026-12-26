# What all build scripts share. Source it from the root of the repository.

direct=mobile/direct
libs=${MESH_LIBS:-$HOME/.cache/mesh-sdk/libs}
manifest=$direct/AndroidManifest.xml
min_android_api=$(sed -n 's/.*minSdkVersion="\([0-9]*\)".*/\1/p' "$manifest")
java_release=8 # the language level of our code; Android and the desktop share it
windows_native=win32-x86-64 # as the libraries name the directory with their Windows code

android_only=("$direct"/{Phone,Background,AndroidKeys,Logs,FieldLogs}.java)
desktop_only=("$direct"/{Desktop,DesktopField,WindowsKeys}.java)

# Everything else is the core: it runs on both and in the simulator.
core=()
for file in "$direct"/*.java; do
  case " ${android_only[*]} ${desktop_only[*]} " in
    *" $file "*) ;;
    *) core+=("$file") ;;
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

check_libs() {
  local expected path file actual
  each_lib '' | while read -r expected path file; do
    [[ -f $file ]] || { echo "Missing $file. Run: bash $direct/libs.sh" >&2; return 1; }
    actual=$(sha256 "$file")
    [[ $actual == "$expected" ]] || { echo "$file has hash $actual, libs.txt says $expected" >&2; return 1; }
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
