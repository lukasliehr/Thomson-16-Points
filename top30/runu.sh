#!/bin/bash
# usage: runu.sh NAME [THREADS=1]            (on the server; NAME: a file top30/cfg/NAME.json)
# One cell without symmetry (runcell.py): 16 labelled points at degree 6 take about 12.7 GB and two to four hours on
# one thread.  Record top30/rec/NAME.json, time and memory top30/logs/NAME.err; the solution of an excluded cell is
# kept in top30/sol.  Floating point; nothing is a certificate.
n=$1; t=${2:-1}
cd ~/Extrapolation/N16/src || exit 1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 TOP30_SOLDIR=$HOME/Extrapolation/N16/top30/sol
[ -s ../top30/rec/$n.json ] && { echo "$n has a record"; exit 0; }
/usr/bin/time -v nice -n 19 ~/N16/env/py/bin/python -B ../top30/runcell.py ../top30/cfg/$n.json $t > ../top30/rec/$n.json 2> ../top30/logs/$n.err
# the exact certificate from the kept solution, and its check (a minute, 0.7 GB; not started if the account is above 110 GiB:
# then certtop.sh makes it later)
[ -s ../top30/sol/$n.npz ] && bash ../top30/runcert.sh "$n" 112
