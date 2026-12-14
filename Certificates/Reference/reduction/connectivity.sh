#!/bin/bash
# This replay assumes the common geometry, degree bounds and 42 link witnesses.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 -fPIC -shared graph/find.cpp -o "$tmp/find.so"
python3 graph/recheck.py results/connectivity.txt --data . --workers "${1:-1}" >"$tmp/replay"
python3 replay.py . results/cut-extra.txt
python3 graph/separators.py "$tmp/find.so" results/connectivity.txt "$tmp/cuts"
cmp "$tmp/cuts.left" results/separators.txt
cat results/connectivity.txt results/cut-extra.txt > "$tmp/more"
python3 graph/finish_cuts.py "$tmp/find.so" "$tmp/cuts.left" "$tmp/more" "$tmp/used"
