#!/bin/bash
# Full stationary proof. Run from N16 with a nonoptimized Python 3 interpreter.
# Optional second argument selects restored ORIGINAL archive files in place of
# the compressed local copies. Neither option relies on saved replay logs.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
jobs=${1:-4}
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || exit 2
if [[ -n ${2:-} ]]; then data=$(realpath "$2"); fi
cd "$(dirname "$0")"/..
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
[[ $(python3 -c 'print(__debug__)') == True ]]
p=smaller/maps/planar/results
bash reduction/verify.sh "$jobs"
bash reduction/connectivity.sh "$jobs"
python3 smaller/stationary/check.py
python3 smaller/stationary/gap.py
bash smaller/bounds/verify.sh
python3 reduction/graph/recheck.py "$p/local.txt" --data reduction --workers "$jobs" > "$tmp/local.log"
bash smaller/maps/planar/replay.sh "$jobs"
python3 smaller/partition.py
python3 smaller/top/verify.py "$jobs"
python3 smaller/zonal/audit.py
python3 smaller/zonal/finish.py
if [[ -n ${data:-} ]]; then
    python3 reduction/graph/recheck.py "$p/archived.txt" --data "$data" \
      --manifest "$data/data/data-files.sha256" --workers "$jobs" > "$tmp/history.log"
else
    python3 reduction/graph/recheck.py "$p/archived.txt" --data smaller/history --workers "$jobs" > "$tmp/history.log"
fi
echo 'PASS  all numerical premises and covers verified. Only the candidate branch survives.'
