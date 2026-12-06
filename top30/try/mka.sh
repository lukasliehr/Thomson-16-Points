#!/bin/bash
# writes the cells of the cover 10.5 (a) for the sampled graphs of rank 1..24 and a list "name group-order least-energy-of-graph"
cd ~/Extrapolation/N16/src || exit 1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
P=~/N16/env/py/bin/python; T=../top30
: > $T/try/acells.txt
for r in $(seq 1 24); do
  ns=$($P -B -c "
import json
t = json.load(open('$T/rec/twil-g%03d.json' % $r))
print(10 if $r == 1 else sum(1 for o in t['order'] if o['W'] < 0.02))")
  modes="hs:2/5:$ns:u"
  for i in $(seq 0 $((ns - 1))); do modes="$modes q:2/5:$ns:$i:u"; done
  nice -n 19 $P -B $T/gcell.py $T/rec/samp30b.json $T/cfg $r $modes > /dev/null 2>> $T/try/mka.err
done
nice -n 19 $P -B - <<'PY' >> ../top30/try/acells.txt
import glob, json, os, re, sys
sys.path.insert(0, ".")
import tbsym
T = "../top30"
for f in sorted(glob.glob(T + "/cfg/g0*-*.json")):
    n = os.path.basename(f)[:-5]
    m = re.match(r"g(\d\d\d)-(hs_2_5_(\d+)_u|q_2_5_(\d+)_(\d+)_u)$", n)
    if not m:
        continue
    r = int(m.group(1))
    tw = json.load(open(T + "/rec/twil-g%03d.json" % r))
    ns = 10 if r == 1 else sum(1 for o in tw["order"] if o["W"] < 0.02)
    if int(m.group(3) or m.group(4)) != ns:
        continue
    cfg = json.load(open(f))
    grp = len(tbsym.automorphisms(cfg))
    soft = tw["order"][len(tw["order"]) - ns:]
    w = min(o["W"] for o in soft) if m.group(2).startswith("hs") else soft[int(m.group(5))]["W"]
    print(n, grp, "%.4f" % tw["eps"], "%.4f" % w)
PY
wc -l < ../top30/try/acells.txt
