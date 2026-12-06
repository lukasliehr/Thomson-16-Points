#!/bin/bash
# timing pilot: one thread, sequential; cells of the first k points of a breadth-first order of X* (plain and saturated), degree 4, two-point degree 12
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
for k in 04 05 06 07 08 09 10 11 12; do
  for v in bfs bfs-sat; do
    f=../cfg/graph-star-k$k-$v-D6.json
    [ -f $f ] || continue
    /usr/bin/time -f "k=$k $v wall %e s user %U s maxrss %M KB" nice -n 19 ~/N16/env/py/bin/python -B tby.py $f --over D=4 --over zonal=12 --over minor_deg=12 > ../enum/pilot/t-k$k-$v.json 2>> ../enum/pilot/time1.log
  done
done
echo finished >> ../enum/pilot/time1.log
