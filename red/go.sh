#!/bin/bash
# usage: go.sh NAME ARGS...   runs tqtest.py ARGS detached at nice 19 with one thread; log: red/logs/NAME.log
cd ~/Extrapolation/N16/red || exit 1
mkdir -p logs
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
name=$1; shift
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B tqtest.py "$@" > logs/$name.log 2>&1 < /dev/null &
echo "started $name pid $!"
