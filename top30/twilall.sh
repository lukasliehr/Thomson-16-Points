#!/bin/bash
# usage: twilall.sh SAMP FIRST LAST [s=2/5]      (on the server)  twil.py for the graphs of rank FIRST..LAST of a sample:
# the edge orders rec/twil-g<rank>.json and the tables logs/twil-g<rank>.txt.  One process, nice 19.
samp=$1; a=$2; b=$3; s=${4:-2/5}
cd ~/Extrapolation/N16/src || exit 1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
for r in $(seq $a $b); do
  rr=$(printf %03d $r)
  [ -s ../top30/rec/twil-g$rr.json ] && continue
  nice -n 19 ~/N16/env/py/bin/python -B ../top30/twil.py $samp $r $s 5 ../top30/rec/twil-g$rr.json > ../top30/logs/twil-g$rr.txt 2>&1
done
