#!/bin/bash
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
g++ -std=c++17 -O3 test.cpp -o "$dir/check"
"$dir/check"
g++ -std=c++17 -O3 mesh.cpp -o "$dir/mesh"
printf '%s\n' 'phones,seed,session_min,reach_pct,policy,trials,minute,hour,day,apart,rescued,deposits,no_deposit,p50,p95,p99'
for seed in 11 22 33; do
  for n in 100 10000 100000 1000000; do
    "$dir/mesh" "$n" "$seed" 2 70 20000
  done
  for params in '1 70' '5 70' '2 100' '2 40'; do
    "$dir/mesh" 100000 "$seed" $params 20000
  done
done
