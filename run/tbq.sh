#!/bin/bash
# usage: tbq.sh CFGDIR JOBS MEMGB NAME [NAME ...]   queue of typed-bound solves, JOBS at a time, one thread each, nice 10
# (detach the queue itself with:  setsid nohup run/tbq.sh ... > logs/queue-X.log 2>&1 &)
cfgdir=$1; jobs=$2; mem=$3; shift 3
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
ulimit -v $((mem * 1024 * 1024))
printf "%s\n" "$@" | xargs -P $jobs -I{} sh -c 'if [ ! -s ../rec/{}.json ]; then nice -n 10 /usr/bin/time -v ~/N16/env/py/bin/python -B tbx.py ../'$cfgdir'/{}.json $TBARGS > ../rec/{}.json 2> ../rec/{}.err < /dev/null; fi; echo done {} $(date +%H:%M:%S)'
