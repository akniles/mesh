#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/../.."
python3 budget.py
sdk=$HOME/.cache/mesh-sdk
export JAVA_HOME=$sdk/jdk PATH=$sdk/jdk/bin:$PATH
bt=$sdk/android-15
api=$sdk/android-35/android.jar
. mobile/direct/build-env.sh
s=$direct
check_libs
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
bash core/build.sh
mkdir -p $w/{dex,classes,pc} dist
unpack_android_libs $w
javac --release $java_release -cp "$(class_path jvm)" -d $w/test "${app[@]}" $s/tests/*.java
java -ea -cp "$w/test:$(class_path jvm)" mesh.direct.Pair
java -ea -cp "$w/test:$(class_path jvm)" mesh.direct.Wire
javac --release $java_release -cp "$api:$w/android-libs/*" -d $w/classes "${app[@]}" "${android_only[@]}"
jar cf $w/src.jar -C $w/classes .
$bt/aapt2 compile --dir mobile/android/res -o $w/res.zip
$bt/aapt2 link --version-code $version_code -I "$api" --manifest $s/AndroidManifest.xml -o $w/base.apk $w/res.zip
java -cp $sdk/r8.jar com.android.tools.r8.D8 --lib "$api" --min-api $min_android_api --output $w/dex $w/src.jar $w/android-libs/*.jar
write_version $w/dex
(cd $w/dex && jar uf $w/base.apk *.dex mesh-version.txt)
jar uf $w/base.apk -C $w/apk lib
$bt/zipalign -f 4 $w/base.apk $w/aligned.apk
k=$HOME/.config/mesh-signing
apk=dist/Mesh-Direct.apk
$bt/apksigner sign --ks $k/android.p12 --ks-pass file:$k/pass --out $apk $w/aligned.apk
$bt/apksigner verify --verbose $apk
$bt/zipalign -c 4 $apk
$bt/aapt2 dump badging $apk | head -15
javac --release $java_release -cp "$(class_path jvm windows)" -d $w/pc "${app[@]}" "${desktop_only[@]}"
unpack_windows_libs $w/pc
write_version $w/pc
jar cfe $w/mesh.jar mesh.direct.Desktop -C $w/pc .
check_file "$(tool windows-java | cut -d" " -f1)" "$sdk/win.zip"
python3 - "$sdk/win.zip" $w <<'PY'
import sys,zipfile,pathlib
with zipfile.ZipFile(sys.argv[1]) as src:
 for f in src.namelist():
  if f.endswith('/'):continue
  dest=pathlib.Path(sys.argv[2])/'runtime'/f.split('/',1)[1];dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(src.read(f))
PY
n=$sdk/nsis; o=$PWD/dist/Mesh-Direct-win64.exe
NSISDIR=$n/usr/share/nsis $n/usr/bin/makensis -V2 -DSRC=$w -DOUT=$o $s/portable.nsi
$n/usr/lib/7zip/7z x -y -o$w/check "$o" | tail -6
cmp "$w/mesh.jar" "$w/check/\$PLUGINSDIR/mesh.jar"
diff -qr "$w/runtime" "$w/check/\$PLUGINSDIR/runtime"
sha256sum $apk "$o"
