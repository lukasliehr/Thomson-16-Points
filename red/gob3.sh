#!/bin/bash
# usage: gob3.sh NAME ARGS...   runs tq3batch.py ARGS detached at nice 19; log: red/logs/NAME.log
cd ~/Extrapolation/N16/red || exit 1
mkdir -p logs out
export PYTHONDONTWRITEBYTECODE=1
name=$1; shift
setsid nohup nice -n 19 ~/N16/env/py/bin/python -B tq3batch.py "$@" > logs/$name.log 2>&1 < /dev/null &
echo "started $name pid $!"
