#!/bin/bash
# side checks after side1 (at most 8 threads): degree 6 and least energies on uniform samples of the kept states of levels 8 and 9
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
while ps -u lukas -o args | grep -q "[s]ide1.sh"; do sleep 20; done
( for k in 08 09; do nice -n 19 $P -B enum16orc.py --file ../enum/smp-A-L$k.txt --out ../enum/orc-A-L$k.jsonl --procs 2 --starts 24; done ) > ../enum/side2-orc.log 2>&1 &
( for k in 08 09; do $P -B enum16deg.py ../enum/smp-A-L$k.txt ../enum/deg-A-L$k.jsonl 6 12 6; done ) > ../enum/side2-d6.log 2>&1 &
wait
