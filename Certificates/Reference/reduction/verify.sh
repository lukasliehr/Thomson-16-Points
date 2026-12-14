#!/bin/bash
# Replay all the local, geometric and degree results, plus the 96 candidate cells.
# Optional argument = number of independent workers for the candidate-cell replay.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 degree/bern.cpp -o "$tmp/bern"
python3 local.py --inner
python3 degree/initial.py
python3 degree/check.py certs/pair.json "$tmp/bern" pair
python3 geometry.py
python3 replay.py . link-witnesses.txt
python3 links.py
python3 degree/check.py certs/d3.json "$tmp/bern" 3
python3 degree/check.py certs/d7.json "$tmp/bern" 7
python3 degree/edges.py certs/m35.json "$tmp/bern"
python3 outer.py "${1:-1}"
