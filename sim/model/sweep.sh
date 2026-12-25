#!/usr/bin/env bash
# Runs the model over ranges of one parameter at a time and prints CSV.
# Usage: bash sim/model/sweep.sh > sim/model/results/sweep.csv
# Common settings are in BASE. Each value takes about 12 minutes.
set -euo pipefail
cd "$(dirname "$0")/../.."
BASE=(--nodes 300 --hours 48 --seeds 3 --csv true)

echo "parameter,value,algorithm,reachable,on_time,low,high,eventually,packets_per_node_hour,android_bg_pct_day,iphone_bg_pct_day,open_in_kbps,open_out_kbps"
sweep() {
  name=$1; shift
  for value in "$@"; do
    bash sim/model/run.sh "${BASE[@]}" "--$name" "$value" 2>&1 | grep -v WARNING \
      | sed "s/^/$name,$value,/"
  done
}

sweep home-open 0.05 0.1 0.25 0.4
sweep loss 0 0.02 0.1
sweep udp-hole 15 30 60 120 200
sweep tcp 120 300 900 3600
sweep switches-per-hour 0.2 1 3 10
