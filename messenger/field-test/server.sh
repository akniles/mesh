#!/usr/bin/env bash
# The log collector on your server. Run it on your own computer; needs ssh and root (or sudo) on the server.
#   bash messenger/field-test/server.sh install <user@server>    first time, and after any change here
#   bash messenger/field-test/server.sh report  <user@server>    numbers and the verdict
#   bash messenger/field-test/server.sh tail    <user@server>    the latest events
#   bash messenger/field-test/server.sh fetch   <user@server>    a copy of the database into dist/, to look for a cause
# MESH_FIELD_RUN names the database, "main" by default. For a repeated test use a new name with every command.
set -euo pipefail
cd "$(dirname "$0")"
command=${1:?install, report, tail or fetch}
server=${2:?Give user@server}
run=${MESH_FIELD_RUN:-main}
[[ $run =~ ^[A-Za-z0-9._-]+$ ]] || { echo "Bad MESH_FIELD_RUN" >&2; exit 1; }
code=/opt/mesh-field
database=/var/lib/mesh-field/$run.sqlite3

on_server() { ssh "$server" "if [ \$(id -u) = 0 ]; then $1; else sudo $1; fi"; }
collector() { on_server "python3 $code/collector.py $1 --db $database"; }

case $command in
  install)
    [[ -f private/config ]] || { echo "First run: bash messenger/field-test/setup.sh <server>" >&2; exit 1; }
    # One archive through ssh, so that no secret is ever an argument of a command.
    printf 'MESH_FIELD_RUN=%s\n' "$run" > private/run
    COPYFILE_DISABLE=1 tar -cf - collector.py report.py mesh-field.service install.sh -C private config run server.pem server.key |
      on_server "sh -c 'd=\$(mktemp -d) && tar -xf - -C \$d && bash \$d/install.sh; s=\$?; rm -rf \$d; exit \$s'"
    ;;
  report) collector report ;;
  tail) collector tail ;;
  fetch)
    mkdir -p ../../dist
    on_server "cat $database" > "../../dist/field-$run.sqlite3"
    echo "dist/field-$run.sqlite3"
    ;;
  *) echo "Unknown command $command" >&2; exit 1 ;;
esac
