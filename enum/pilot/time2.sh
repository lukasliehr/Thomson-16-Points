#!/bin/bash
# tolerance pilot: one thread, sequential
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
for tol in 1e-9 1e-7 1e-6 1e-5; do
  for f in graph-star-k10-bfs-D6 ext8-002 ext8-010 ext8-018 ext8-015 ext8-063 ext10-002 ext10-013; do
    ov="--over D=4 --over zonal=12 --over minor_deg=12"
    /usr/bin/time -f "tol=$tol $f wall %e s maxrss %M KB" nice -n 19 $P -B tby.py ../cfg/$f.json $ov --tol $tol > ../enum/pilot/u-$f-$tol.json 2>> ../enum/pilot/time2.log
  done
done
echo finished >> ../enum/pilot/time2.log
