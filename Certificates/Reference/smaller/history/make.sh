#!/bin/bash
# Optional regeneration on this machine from the read-only archive on Worldstream.
set -euo pipefail
cd "$(dirname "$0")"/../..
export PYTHONDONTWRITEBYTECODE=1
python3 reduction/graph/recheck.py smaller/maps/planar/results/archived.txt --paths |
    ssh -o BatchMode=yes -o ConnectTimeout=10 worldstream 'cd ~/Extrapolation/N16 && tar cf - -T -' |
    nice -n 19 python3 smaller/history/compact.py ../Thomson-16-Points/data/data-files.sha256 "${1:-8}"
