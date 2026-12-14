#!/bin/bash
# Optional end-to-end search for the new zonal bounds in a fresh directory.
# The stored evidence remains untouched. Requires NumPy and a Linux fork pool.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
[[ $# == 1 || $# == 2 ]] || { echo 'usage: bash smaller/zonal/regenerate.sh NEW_DIRECTORY [WORKERS]' >&2; exit 2; }
jobs=${2:-4}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || exit 2
mkdir "$1"
out=$(realpath "$1")
cd "$(dirname "$0")"/../..
base=smaller/zonal
start=$SECONDS
python3 "$base/fast.py" "$out" --keys smaller/results/full-graphs.txt.gz --workers "$jobs" > "$out/flat.log"
tail -n1 "$out/flat.log"
cat "$out/fast-left.txt" smaller/results/required-top.txt | gzip -n > "$out/pending.txt.gz"
python3 "$base/parallel.py" "$out/pending.txt.gz" "$out/trees" --workers "$jobs" > "$out/search.log"
echo "Elapsed generation seconds $((SECONDS-start))"
python3 "$base/compare.py" "$out"
