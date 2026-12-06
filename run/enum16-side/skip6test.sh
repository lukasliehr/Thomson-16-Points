#!/bin/bash
# usage: skip6test.sh RUN THETA "LEVELS" PROCS [WAITLOG]
# Experiment (floating point; nothing here is a certificate).  A run with --tau-lo keeps a candidate without a solve of
# degree 6 when its own bound of degree 4 is below E* + tau_lo ("skip6").  Here these candidates of the levels LEVELS
# of the run enum/RUN (kept candidate patterns in cands-L<k>.jsonl with a solve of degree 4 and none of degree 6 on
# record at the contact threshold THETA) are solved with degree 6, PROCS at a time, nice 19: how many of them would
# degree 6 exclude?  Every one that it excludes is a state that the run carries on for nothing.
# WAITLOG: start only when this log file has a line "done" (to run after another experiment).
# Files: enum/skip6-RUN.txt (keys and their bound of degree 4), enum/skip6-RUN.jsonl (the solves), enum/skip6-RUN.log.
# Table:  python3 run/enum16-side/fcheck.py margin rec/enum16/solves.jsonl,enum/skip6-RUN.jsonl THETA LEVEL -0.04
run=$1; th=$2; levels=$3; p=$4; w=$5
cd ~/Extrapolation/N16 || exit 1
if [ -n "$w" ]; then until grep -q "^done" "$w" 2>/dev/null; do sleep 20; done; fi
python3 - "$run" "$th" $levels > enum/skip6-$run.txt <<'PY'
import json, sys
run, th, levels = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3:]]
S4, S6 = {}, set()
for f in ("rec/enum16/solves.jsonl", f"enum/skip6-{run}.jsonl"):
    try:
        fh = open(f)
    except Exception:
        continue
    for l in fh:
        try:
            r = json.loads(l)
        except Exception:
            continue
        if r.get("theta", "2/5") != th or "safe" not in r:
            continue
        if r["D"] == 4:
            S4[r["key"]] = r["safe"]
        elif r["D"] == 6:
            S6.add(r["key"])
out = {}
for k in levels:
    for l in open(f"rec/enum16/{run}/cands-L{k:02d}.jsonl"):
        x = json.loads(l)
        if x["st"] == "A" and x["k2"] in S4 and x["k2"] not in S6:
            out[x["k2"]] = S4[x["k2"]]
for k in sorted(out, key=lambda k: (int(k.split(".")[0]), k)):
    print(k, f"{out[k]:.6f}")
PY
echo "$(date) $(wc -l < enum/skip6-$run.txt) kept candidates of the levels $levels of $run without a solve of degree 6; $p solves at a time" >> enum/skip6-$run.log
cd src
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=$th ENUM16_DEG_ORDER=file NUMBA_CACHE_DIR=$HOME/Extrapolation/N16/enum/numba
nice -n 19 ~/N16/env/py/bin/python -B enum16deg.py ../enum/skip6-$run.txt ../enum/skip6-$run.jsonl 6 12 $p >> ../enum/skip6-$run.log 2>&1
echo "done $(date)" >> ../enum/skip6-$run.log
