#!/usr/bin/env bash
# Blackhole Sybil attack: the adversary runs a share q of all nodes, all open and
# always online, and they drop every message stored with them.
# Usage: bash sim/model/attacks.sh > sim/model/results/attacks.csv
set -euo pipefail
cd "$(dirname "$0")/../.."
BASE=(--nodes 300 --hours 48 --seeds 3 --csv true --algorithms mailbox,friend-trust,healing,kademlia,kademlia-trust)

echo "sybil_share,replicas,algorithm,reachable,on_time,low,high,eventually,packets_per_node_hour,android_bg_pct_day,iphone_bg_pct_day,open_in_kbps,open_out_kbps"
for replicas in 3 7; do
  for q in 0 0.05 0.1 0.2 0.3; do
    bash sim/model/run.sh "${BASE[@]}" --sybil-share "$q" --replicas "$replicas" 2>&1 \
      | grep -v WARNING | grep -v "^ceiling," | sed "s/^/$q,$replicas,/"
  done
done
