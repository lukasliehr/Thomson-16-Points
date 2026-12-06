#!/bin/bash
# usage: side13.sh THETA TAG LEVEL PROCS [THREADS=1] [LIMIT=0] [LO=-9]
# Check of the forecast runs with real solves of degree 6 (floating point; nothing here is a certificate).  Takes the
# patterns of level LEVEL at the contact threshold THETA whose own solve of degree 4 is on record (tag L<LEVEL>:full in
# rec/enum16/solves.jsonl) and does not exclude them (corrected bound at most E* + 1e-4) but lies above E* + LO, and
# solves their cells with degree 6: PROCS solves at a time with THREADS threads each, nice 19.  LIMIT > 0: a random
# sample of that many patterns.  Files: enum/cal-TAG-L<k>.txt (keys and their bound of degree 4), enum/cal-TAG-L<k>.jsonl
# (the solves), enum/cal-TAG-L<k>.log.  Patterns that are in the .jsonl already are skipped, so the script can be run
# again when the level has more solves.  Table:
#   python3 run/enum16-side/fcheck.py margin rec/enum16/solves.jsonl,enum/cal-TAG-L<k>.jsonl THETA LEVEL -0.03
th=$1; tag=$2; lv=$3; p=$4; t=${5:-1}; lim=${6:-0}; lo=${7:--9}
L=$(printf %02d $lv)
cd ~/Extrapolation/N16 || exit 1
python3 - "$th" "$lv" "$lo" > enum/cal-$tag-L$L.txt <<'EOF'
import json, sys
th, lv, lo = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
K = {}
for l in open("rec/enum16/solves.jsonl"):
    r = json.loads(l)
    if r.get("theta", "2/5") == th and r["D"] == 4 and r["n"] == lv and r["tag"] == f"L{lv}:full" and r["st"] == "A" and r["safe"] > lo:
        K[r["key"]] = r["safe"]
for k in sorted(K):
    print(k, f"{K[k]:.6f}")
EOF
echo "$(date) $(wc -l < enum/cal-$tag-L$L.txt) patterns of level $lv at theta $th; $p solves at a time, $t threads each, limit $lim" >> enum/cal-$tag-L$L.log
cd src
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=$t ENUM16_THETA=$th
nice -n 19 ~/N16/env/py/bin/python -B enum16deg.py ../enum/cal-$tag-L$L.txt ../enum/cal-$tag-L$L.jsonl 6 12 $p $lim 5 $t >> ../enum/cal-$tag-L$L.log 2>&1
echo "$(date) done" >> ../enum/cal-$tag-L$L.log
