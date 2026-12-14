#!/bin/bash
# From an N16 verification tree, invoke with /absolute/path/to/plantri.c [workers].
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
base=$(cd "$(dirname "$0")" && pwd)
jobs=${2:-4}
[[ "$jobs" =~ ^[1-9][0-9]*$ ]]
gcc -std=c11 -O3 -march=native "$1" -o "$d/plantri"
g++ -std=c++20 -Wall -O3 -march=native "$base/filter.cpp" -o "$d/filter"
g++ -std=c++20 -O3 -march=native "$base/coverage.cpp" reduction/graph/find.cpp -o "$d/coverage"
python3 "$base/lists.py" "$d"
sort -u reduction/link-witnesses.txt smaller/maps/planar/results/witnesses.txt reduction/results/connectivity.txt reduction/results/cut-extra.txt > "$d/forbid"
"$d/plantri" -pc1m4e36:42 -v 16 | "$d/filter" > "$d/rows"
bytes=$(wc -c <"$d/rows")
n=$((bytes / 32))
[[ $n -ge 1534046 && $((n*32)) -eq $bytes ]]
pids=()
for ((i=0;i<jobs;i++)); do
    "$d/coverage" "$d/rows" "$d/forbid" "$d/whole" "$((i*n/jobs))" "$(((i+1)*n/jobs))" >"$d/$i.ids" 2>"$d/$i.count" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid" || { cat "$d"/*.count; exit 1; };done
cat "$d"/*.count
sort -n "$d"/*.ids | cmp - <(seq 0 53789)
echo 'PASS  53790 full graphs matched exactly once. Every other row has a checked forbidden injection.'
