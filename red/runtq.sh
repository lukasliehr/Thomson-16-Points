#!/bin/bash
# usage: runtq.sh NAME THREADS MAXLEVEL [arguments of enum16run.py ...]
# A named run of the enumeration with the copies of the driver in red/ (degree 100 + K = the sampled bound of tq.py),
# detached, nice 19, one thread per solve.  Working files red/enum/NAME, level files red/rec/NAME, its own solves in
# red/rec/solves-tq.jsonl; the solves of the production record are read and never written.
# Stop gently: touch ~/Extrapolation/N16/red/enum/NAME/STOP
name=$1; t=$2; l=$3; shift 3
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export NUMBA_CACHE_DIR=$HOME/Extrapolation/N16/enum/numba
export PYTHONPATH=$HOME/Extrapolation/N16/src
w=$HOME/Extrapolation/N16/red/enum/$name
mkdir -p "$w" ~/Extrapolation/N16/red/rec/$name
cd ~/Extrapolation/N16/red
if [ -f "$w/run.pid" ] && kill -0 "$(cat "$w/run.pid")" 2>/dev/null; then echo "already running: pid $(cat "$w/run.pid")"; exit 1; fi
rm -f "$w/STOP"
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B enum16run.py --work "$w" --rec rec/$name --solves ${SOLVES:-rec/solves-tq.jsonl} --solves-read ../rec/enum16/solves.jsonl --threads "$t" --maxlevel "$l" "$@" >> "$w/run.log" 2>&1 < /dev/null &
echo $! > "$w/run.pid"
echo "started $name pid $!"
