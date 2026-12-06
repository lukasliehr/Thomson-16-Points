#!/bin/bash
# usage: gob.sh NAME ARGS...   runs tqbatch.py ARGS detached at nice 19; log: red/logs/NAME.log
cd ~/Extrapolation/N16/red || exit 1
mkdir -p logs out
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
name=$1; shift
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B tqbatch.py "$@" > logs/$name.log 2>&1 < /dev/null &
echo "started $name pid $!"
