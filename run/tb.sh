#!/bin/bash
# usage: tb.sh CFGDIR NAME MEMGB [tbx-args...]   one typed-bound solve, detached, one thread, nice 10, memory cap (ulimit -v)
# record: rec/NAME.json, stderr and /usr/bin/time output: rec/NAME.err.  Prints the PID.
cfgdir=$1; name=$2; mem=$3; shift 3
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
ulimit -v $((mem * 1024 * 1024))
setsid nohup nice -n 10 /usr/bin/time -v ~/N16/env/py/bin/python -B tbx.py ../$cfgdir/$name.json "$@" > ../rec/$name.json 2> ../rec/$name.err < /dev/null &
echo "started $name pid $!"
