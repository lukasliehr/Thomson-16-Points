#!/bin/bash
# Direct stationarity search, or an optional comparison from the previous 11-point roots.
set -euo pipefail
cd "$(dirname "$0")"/../../..
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=smaller/maps/planar
jobs=${1:-1}
mode=${2:-direct}
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || exit 2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sort -u reduction/results/{patterns.txt,recovered.keys,cut-extra.txt} \
    reduction/link-witnesses.txt > "$tmp/all"
[[ $(wc -l < "$tmp/all") == 13257 ]]
case "$mode" in
    direct)
        seeds=direct
        pool="$d/results/witnesses.txt"
        comm -23 "$pool" "$tmp/all" > "$tmp/unknown"
        [[ ! -s "$tmp/unknown" ]] ;;
    full)
        seeds=direct
        pool="$tmp/all" ;;
    eleven)
        seeds=smaller/maps/results/roots-11.txt
        pool="$tmp/all" ;;
    *) exit 2 ;;
esac
g++ -std=c++20 -O3 -march=native "$d/planar.cpp" -o "$tmp/planar"
pids=()
for ((i=0;i<jobs;i++)); do
    nice -n 19 "$tmp/planar" reduction/links.txt "$seeds" "$pool" "$i" "$jobs" "$tmp/$i.used" > "$tmp/$i.part" 2> "$tmp/$i.log" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
for log in "$tmp"/*.log; do sed -n '/^Shard /,$p' "$log"; done
printf "Distinct exclusions used "
cut -d" " -f1 "$tmp"/*.used | sort -u | wc -l
sort -u "$tmp"/*.part > "$tmp/graphs.txt"
gzip -dc "$d/results/graphs.txt.gz" | cmp "$tmp/graphs.txt" -
printf "Sorted output digest "
sha256sum < "$tmp/graphs.txt"
python3 "$d/summary.py" "$tmp/graphs.txt"
if [[ "$mode" == eleven ]]; then
    python3 "$d/filter.py" "$tmp/filtered"
    cmp "$tmp/graphs.txt" "$tmp/filtered"
    echo "Verified equality with the filtered general census."
fi
