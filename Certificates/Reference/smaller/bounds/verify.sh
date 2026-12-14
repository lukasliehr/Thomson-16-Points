#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"/../..
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 reduction/degree/bern.cpp -o "$tmp/bern"
d=smaller/bounds
python3 "$d/check_cross.py" "$d/certs/no-crossing.json" "$tmp/bern"
python3 "$d/check_stats.py" "$tmp/bern" "$d"/certs/{m36,h1,n4,m37h,m43h,n4h}.json
python3 "$d/check_faces.py" "$tmp/bern" "$d"/certs/{quadrilaterals,pentagon-a,pentagon-b}.json
