#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/../.."
python3 budget.py
sdk=$HOME/.cache/mesh-sdk
export JAVA_HOME=$sdk/jdk PATH=$sdk/jdk/bin:$PATH
bt=$sdk/android-15
api=$sdk/android-35/android.jar
s=mobile/probe
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir -p $w/{dex,classes,pc} dist
javac --release 8 -d $w/test $s/{Probe,tests/Pair}.java
java -ea -cp $w/test mesh.Pair
javac --release 8 -cp "$api" -d $w/classes $s/{Probe,Phone}.java
jar cf $w/src.jar -C $w/classes .
$bt/aapt2 compile --dir mobile/android/res -o $w/res.zip
$bt/aapt2 link -I "$api" --manifest $s/AndroidManifest.xml -o $w/base.apk $w/res.zip
$bt/d8 --lib "$api" --min-api 26 --output $w/dex $w/src.jar
jar uf $w/base.apk -C $w/dex classes.dex
$bt/zipalign -f 4 $w/base.apk $w/aligned.apk
k=$HOME/.config/mesh-signing
apk=dist/MeshProbe-0.1.apk
$bt/apksigner sign --ks $k/android.p12 --ks-pass file:$k/pass --out $apk $w/aligned.apk
$bt/apksigner verify --verbose $apk
$bt/zipalign -c 4 $apk
$bt/aapt2 dump badging $apk | head -15
javac --release 8 -d $w/pc $s/{Probe,Desktop}.java
jar cfe $w/probe.jar mesh.Desktop -C $w/pc .
python3 - "$sdk/win.zip" $w/probe.jar <<'PY'
import sys,hashlib,zipfile
assert hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()=='7ac4b62ed405c724dfd5731442f77a655d0bfc8dd3e92921702292280aa75f55'
with zipfile.ZipFile(sys.argv[1]) as src,zipfile.ZipFile('dist/MeshProbe-0.1-win64.zip','w',zipfile.ZIP_DEFLATED) as out:
 for f in src.namelist():
  if not f.endswith('/'):out.writestr('MeshProbe/runtime/'+f.split('/',1)[1],src.read(f))
 out.write(sys.argv[2],'MeshProbe/probe.jar')
 out.writestr('MeshProbe/MeshProbe.cmd','@echo off\r\ncd /d "%~dp0"\r\nstart "" "runtime\\bin\\javaw.exe" -jar probe.jar\r\n')
PY
sha256sum $apk dist/MeshProbe-0.1-win64.zip
