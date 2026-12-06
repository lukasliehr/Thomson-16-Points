#!/bin/bash
# usage: enum16x.sh NAME THREADS MAXLEVEL [arguments of enum16run.py ...]
# A named run of the enumeration (src/enum16run.py), detached, nice 19, one thread per solve.
# Working files: enum/NAME/ (run.log, run.pid, STOP); level files: rec/enum16/NAME/ ; solves: rec/enum16/solves.jsonl
# (shared by all runs: a solve is a fact about a pattern, a degree and a contact threshold; SOLVES=path changes the file).
# Stop gently:  touch ~/Extrapolation/N16/enum/NAME/STOP     Stop at once:  kill $(cat ~/Extrapolation/N16/enum/NAME/run.pid)
# A stopped run continues where it was when started again with the same arguments.
name=$1; t=$2; l=$3; shift 3
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export NUMBA_CACHE_DIR=$HOME/Extrapolation/N16/enum/numba
w=$HOME/Extrapolation/N16/enum/$name
mkdir -p "$w" ~/Extrapolation/N16/rec/enum16/$name
cd ~/Extrapolation/N16/src
if [ -f "$w/run.pid" ] && kill -0 "$(cat "$w/run.pid")" 2>/dev/null; then echo "already running: pid $(cat "$w/run.pid")"; exit 1; fi
rm -f "$w/STOP"
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B enum16run.py --work "$w" --rec ../rec/enum16/$name --solves ${SOLVES:-../rec/enum16/solves.jsonl} --threads "$t" --maxlevel "$l" "$@" >> "$w/run.log" 2>&1 < /dev/null &
echo $! > "$w/run.pid"
echo "started $name pid $!"
