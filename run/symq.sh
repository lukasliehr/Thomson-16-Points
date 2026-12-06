#!/bin/bash
# usage: symq.sh JOBS MEMGB NAME [NAME ...]   queue of symmetry-reduced solves (tbsym.py) of cfg/NAME.json, JOBS at a time
# records rec/NAME.sym.json ; detach with setsid nohup ... &
jobs=$1; mem=$2; shift 2
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
ulimit -v $((mem * 1024 * 1024))
printf "%s\n" "$@" | xargs -P $jobs -I{} sh -c 'if [ ! -s ../rec/{}.sym.json ]; then nice -n 10 /usr/bin/time -v ~/N16/env/py/bin/python -B tbsym.py ../cfg/{}.json $SYMARGS > ../rec/{}.sym.json 2> ../rec/{}.sym.err < /dev/null; fi; echo done {} $(date +%H:%M:%S)'
