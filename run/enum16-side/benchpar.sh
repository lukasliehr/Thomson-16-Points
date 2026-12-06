#!/bin/bash
# usage: benchpar.sh KEY D METHOD "N1 N2 ..." [THETA=1/5] [THREADS=1]
# Throughput of the machine: N copies of the same solve at the same time, for each N of the list; prints the mean and the
# largest solve time and the solves per hour.  Results: enum/speed/par-*.jsonl.  A timing, not a certificate.
key=$1; D=$2; m=$3; ns=$4; th=${5:-1/5}; t=${6:-1}
cd ~/Extrapolation/N16/run/enum16-side
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 ENUM16_THETA=$th
mkdir -p ../../enum/speed
for n in $ns; do
  out=../../enum/speed/par-$(echo $key | cut -d. -f1)-D$D-$m-t$t-n$n.jsonl
  rm -f $out
  for i in $(seq 1 $n); do nice -n 19 $P -B speed16.py $key $D $m $t >> $out 2>/dev/null & done
  wait
  $P - "$out" $n $t <<'PY'
import json, sys
r = [json.loads(l) for l in open(sys.argv[1])]
n, t = int(sys.argv[2]), int(sys.argv[3])
s = [x["solve_s"] + x["build_s"] for x in r]
print(f"N={n:3d} threads={t} method={r[0]['method']} n={r[0]['key'].split('.')[0]} D={r[0]['D']}: solve+build mean {sum(s)/len(s):8.1f} s, max {max(s):8.1f} s, "
      f"it {r[0]['it']}, b {r[0]['b']:+.6f}, rss {max(x['rss_mb'] for x in r):.0f} MB, solves/hour {3600*n/(sum(s)/len(s)):8.0f}", flush=True)
PY
done
