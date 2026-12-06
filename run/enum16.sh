#!/bin/bash
# usage: enum16.sh THREADS MAXLEVEL [arguments of enum16run.py ...]
# The enumeration along breadth-first chains (src/enum16run.py), detached, nice 19, one thread per solve.
# Log: enum/run.log.  PID of the master: enum/run.pid (its workers are its children).
# Stop gently:  touch ~/Extrapolation/N16/enum/STOP   (running solves finish, then the master exits; remove the file before
#               starting again).   Stop at once:  kill $(cat ~/Extrapolation/N16/enum/run.pid)
# A stopped run continues where it was when started again with the same arguments.
t=$1; l=$2; shift 2
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export NUMBA_CACHE_DIR=$HOME/Extrapolation/N16/enum/numba
mkdir -p ~/Extrapolation/N16/enum ~/Extrapolation/N16/rec/enum16
cd ~/Extrapolation/N16/src
if [ -f ../enum/run.pid ] && kill -0 "$(cat ../enum/run.pid)" 2>/dev/null; then echo "already running: pid $(cat ../enum/run.pid)"; exit 1; fi
rm -f ../enum/STOP
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B enum16run.py --work ../enum --rec ../rec/enum16 --threads "$t" --maxlevel "$l" "$@" >> ../enum/run.log 2>&1 < /dev/null &
echo $! > ../enum/run.pid
echo "started pid $!"
