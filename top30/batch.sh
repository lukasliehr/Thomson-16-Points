#!/bin/bash
# usage: batch.sh PROCS NAME [NAME ...]        (on the server; each NAME a file top30/cfg/NAME.json)
# Solves the cells with tbsym.py (which reduces by whatever symmetry the cell has), PROCS at a time, nice 19, one
# thread each.  Records top30/rec/NAME.sym.json, time and memory top30/logs/NAME.err; a cell with a record is skipped.
# Floating point; nothing is a certificate.
procs=$1; shift
cd ~/Extrapolation/N16/src || exit 1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
one() {
  n=$1
  [ -s ../top30/rec/$n.sym.json ] && return 0
  /usr/bin/time -v nice -n 19 ~/N16/env/py/bin/python -B tbsym.py ../top30/cfg/$n.json > ../top30/rec/$n.sym.json 2> ../top30/logs/$n.err
}
export -f one
printf '%s\n' "$@" | xargs -P "$procs" -I{} bash -c 'one {}'
