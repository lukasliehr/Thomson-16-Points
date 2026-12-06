#!/bin/bash
# usage: tyq.sh JOBS MEMGB SUFFIX "OVERRIDES" NAME [NAME ...]
# queue of typed-bound solves with tby.py (two-point terms etc.), JOBS at a time, one thread each, nice 10.
# OVERRIDES: e.g. "--over zonal=24 --over minor_deg=24"; records rec/NAME-SUFFIX.json
jobs=$1; mem=$2; suf=$3; ov=$4; shift 4
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd ~/Extrapolation/N16/src
ulimit -v $((mem * 1024 * 1024))
export SUF="$suf" OV="$ov"
printf "%s\n" "$@" | xargs -P $jobs -I{} sh -c 'if [ ! -s ../rec/{}-$SUF.json ]; then nice -n 10 /usr/bin/time -v ~/N16/env/py/bin/python -B tby.py ../cfg/{}.json $OV --over "name=\"{}-$SUF\"" > ../rec/{}-$SUF.json 2> ../rec/{}-$SUF.err < /dev/null; fi; echo done {}-$SUF $(date +%H:%M:%S)'
