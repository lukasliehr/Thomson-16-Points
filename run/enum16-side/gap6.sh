#!/bin/bash
# usage: gap6.sh RUN TAG THETA LEVEL LIMIT PROCS [WAITLOG]
# Runs the experiment gaptest6.py (the sub-patterns with one and two points fewer of candidates of a level, with degree
# 4 and degree 6; floating point, nothing is a certificate) on the thinned run rec/enum16/RUN, nice 19, PROCS solves at
# a time.  WAITLOG: start only when that log file has a line beginning with "done" (to run after another experiment).
# Files: enum/gap6-TAG-L<k>.jsonl and .log.  Table:
#   (cd src; ENUM16_THETA=THETA ~/N16/env/py/bin/python -B ../run/enum16-side/gaptest6.py table ../rec/enum16/RUN LEVEL ../enum/gap6-TAG-L<k>.jsonl)
run=$1; tag=$2; th=$3; lv=$4; lim=$5; p=$6; w=$7
L=$(printf %02d $lv)
cd ~/Extrapolation/N16 || exit 1
if [ -n "$w" ]; then until grep -q "^done" "$w" 2>/dev/null; do sleep 20; done; fi
cd src
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=$th NUMBA_CACHE_DIR=$HOME/Extrapolation/N16/enum/numba
nice -n 19 ~/N16/env/py/bin/python -B ../run/enum16-side/gaptest6.py run ../rec/enum16/$run $lv ../enum/gap6-$tag-L$L.jsonl $lim $p 0 $lim >> ../enum/gap6-$tag-L$L.log 2>&1
