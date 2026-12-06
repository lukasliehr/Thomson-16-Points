#!/bin/bash
# Invariant top-level cells C(a, b, c) of the contact graph of X* (mktop16.py), degree 6, one process each at nice 19
# (about 2 GB and 1 to 2 minutes each).  Records: rec/top-*.sym.json.
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
for name in $($P -B ../run/enum16-side/mktop16.py ../cfg "$@"); do
  [ -s ../rec/$name.sym.json ] && continue
  ( nice -n 19 $P -B tbsym.py ../cfg/$name.json > ../rec/$name.sym.json 2> ../rec/$name.sym.err ) &
done
wait
