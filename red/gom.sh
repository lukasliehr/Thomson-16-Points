#!/bin/bash
# usage: gom.sh KEY MODE [D]   runs mixtest.py detached at nice 19, one thread; output appended to red/out/mix.jsonl, log red/logs/mix-<pid>.log
cd ~/Extrapolation/N16/red || exit 1
mkdir -p logs out
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 ENUM16_THETA=${THETA:-3/10}
setsid nohup nice -n 19 bash -c "~/N16/env/py/bin/python -B mixtest.py $1 $2 ${3:-6} 2> logs/mix-$1-$2.err | tail -n 1 >> out/mix.jsonl" > /dev/null 2>&1 < /dev/null &
echo "started $1 $2"
