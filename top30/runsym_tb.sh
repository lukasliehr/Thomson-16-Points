#!/bin/bash
# usage: runsym.sh NAME [pairs] [triples] [bp]        (on the server; NAME: a file top30/cfg/NAME.json)
# Solves the invariant cell NAME with tbsym.py, after adding the products of interval constraints named (addcuts.py).
# Record: top30/rec/NAME[+opts].sym.json ; time and memory: top30/logs/NAME[+opts].err .  Floating point; no certificate.
name=$1; shift
cd ~/Extrapolation/N16/src || exit 1
P=~/N16/env/py/bin/python
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=${THREADS:-1} PYTHONDONTWRITEBYTECODE=1
out=$name
if [ $# -gt 0 ]; then
  out="$name+$(echo "$@" | tr ' ' '\n' | sort | tr '\n' '+' | sed 's/+$//')"
  $P -B ../top30/addcuts.py ../top30/cfg/$name.json ../top30/cfg/$out.json "$@" > /dev/null || exit 1
fi
/usr/bin/time -v nice -n 19 $P -B tbsym.py ../top30/cfg/$out.json --threads ${THREADS:-1} > ../top30/rec/$out.sym.json 2> ../top30/logs/$out.err
