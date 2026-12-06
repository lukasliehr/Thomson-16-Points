#!/bin/bash
# side checks for the variant (threshold 1/5, first point of least degree), after the degree-6 job of level 12 of the main
# run has ended: least energies for all live states of levels 8 to 11 (2 threads); degree 6 on samples of levels 11, 10, 9
# (4 threads, up to 3.2 GB each)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=1/5
while ps -u lukas -o args | grep -q "[e]num16orc.py --file ../enum/all-A-L12.txt"; do sleep 30; done
( for k in 11 10 09 08; do nice -n 19 $P -B enum16orc.py --file ../enum/all-V-L$k.txt --out ../enum/orc-V-L$k.jsonl --procs 2 --starts 40; done ) > ../enum/side7-orc.log 2>&1 &
( while ps -u lukas -o args | grep -q "[e]num16deg.py ../enum/smp-A-L12.txt"; do sleep 30; done; for k in 11 10 09; do $P -B enum16deg.py ../enum/smp-V-L$k.txt ../enum/deg-V-L$k.jsonl 6 12 4; done ) > ../enum/side7-d6.log 2>&1 &
wait
