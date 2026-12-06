#!/bin/bash
# usage: runover.sh NAME TAG KEY=JSON [KEY=JSON ...]     (on the server; NAME: a file top30/cfg/NAME.json)
# Solves the invariant cell NAME with tbsym.py with keys of the configuration replaced (e.g. D=8, zonal=12 minor_deg=12).
# Record: top30/rec/NAME@TAG.sym.json ; time and memory: top30/logs/NAME@TAG.err .  Floating point; no certificate.
name=$1; tag=$2; shift 2
cd ~/Extrapolation/N16/src || exit 1
P=~/N16/env/py/bin/python
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=${THREADS:-1} PYTHONDONTWRITEBYTECODE=1
ov=""; for kv in "$@"; do ov="$ov --over $kv"; done
/usr/bin/time -v nice -n 19 $P -B tbsym.py ../top30/cfg/$name.json --threads ${THREADS:-1} $ov > ../top30/rec/$name@$tag.sym.json 2> ../top30/logs/$name@$tag.err
