#!/bin/bash
# Reviewer's script: do the tiny certificates (rv_tiny.py build) and the adversary (rv_tiny.py climb) notice the
# deliberately broken copies of the checker in out/mutants/ (made by rv_mutants.py)?   usage: run_tiny_mutants.sh PART(0|1) [SECONDS=4]
cd "$(dirname "$0")" || exit 2
part=${1:-0}; secs=${2:-4}; i=0
for d in out/mutants/*/; do
  n=$(basename "$d"); i=$((i+1)); [ $((i % 2)) -eq "$part" ] || continue
  b=$(RV_CHECKER_DIR=$d python3 -B rv_tiny.py build 2>&1 | grep -c FAILED)
  c=$(RV_CHECKER_DIR=$d python3 -B rv_tiny.py climb "$secs" 1 2>&1 | grep -c "SOUNDNESS BUG")
  echo "$n: build: $b of 4 lines FAILED; climb: $c of 15 cases ended above the true minimum"
done
