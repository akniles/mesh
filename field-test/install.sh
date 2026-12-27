#!/usr/bin/env bash
# The part of `server.sh install` that runs on the server, as root, next to the files it installs.
set -euo pipefail
cd "$(dirname "$0")"
. ./config
python3 -c 'import sys; sys.exit(sys.version_info < (3, 8))' || { echo "The server needs Python 3.8 or newer" >&2; exit 1; }
install -d -m 755 /opt/mesh-field
install -d -m 700 /etc/mesh-field
install -m 644 collector.py report.py /opt/mesh-field/
install -m 600 server.pem server.key /etc/mesh-field/
cat config run > environment
install -m 600 environment /etc/mesh-field.env
install -m 644 mesh-field.service /etc/systemd/system/
systemctl daemon-reload
systemctl enable --quiet mesh-field
systemctl restart mesh-field
for _ in 1 2 3 4 5 6 7 8 9 10; do
  sleep 1
  if curl -fsS --cacert server.pem --resolve "$MESH_FIELD_HOST:$MESH_FIELD_PORT:127.0.0.1" "https://$MESH_FIELD_HOST:$MESH_FIELD_PORT/mesh/health" 2>/dev/null; then
    echo "The collector works. Open TCP port $MESH_FIELD_PORT in the firewall."
    exit 0
  fi
done
echo "The collector does not answer:" >&2
journalctl -u mesh-field -n 20 --no-pager >&2
exit 1
