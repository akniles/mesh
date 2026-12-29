#!/usr/bin/env bash
# Once before a field test: makes the secrets of this test in messenger/field-test/private/.
#   bash messenger/field-test/setup.sh <host name or IP of the server> [port]
set -euo pipefail
cd "$(dirname "$0")"
host=${1:?Give the host name or the IP address of the server}
port=${2:-8766}
valid_days=${MESH_CERT_DAYS:-365}
key_days=${MESH_SIGNING_DAYS:-10000}
umask 077
mkdir -p private
cd private

if [[ -f config ]]; then
  echo "messenger/field-test/private/config is already here. Delete it to make a new code and a new certificate." >&2
  exit 1
fi

# The clients trust this one certificate and nothing else.
if [[ $host =~ ^[0-9.]+$ ]]; then name=IP:$host; else name=DNS:$host; fi
openssl req -x509 -newkey rsa:2048 -nodes -days "$valid_days" -subj "/CN=Mesh field test" \
  -addext "subjectAltName=$name" -keyout server.key -out server.pem 2>/dev/null

# Android updates an app only if the new version has the same signature, so this key is never replaced.
if [[ ! -f android.p12 ]]; then
  openssl rand -hex 24 > android.pass
  openssl req -x509 -newkey rsa:3072 -nodes -days "$key_days" -subj "/CN=Mesh Field Test" -keyout signing.key -out signing.pem 2>/dev/null
  openssl pkcs12 -export -name mesh-field -inkey signing.key -in signing.pem -passout file:android.pass -out android.p12
  rm signing.key signing.pem
fi

printf '%s\n' "MESH_FIELD_HOST=$host" "MESH_FIELD_PORT=$port" "MESH_FIELD_CODE=$(openssl rand -hex 24)" > config
echo "Done. Copy messenger/field-test/private/ to a second safe place: without android.p12 testers cannot update."
