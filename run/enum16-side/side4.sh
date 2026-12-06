#!/bin/bash
# side checks: least energies for all live states of levels 8 to 10 (2 threads); degree 6 on the sample of level 10 after
# the degree-6 job of level 9 has ended (4 threads)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
( for k in 10 09 08; do nice -n 19 $P -B enum16orc.py --file ../enum/all-A-L$k.txt --out ../enum/orc-A-L$k.jsonl --procs 2 --starts 40; done ) > ../enum/side4-orc.log 2>&1 &
( while ps -u lukas -o args | grep -q "[e]num16deg.py ../enum/smp-A-L09.txt"; do sleep 30; done; $P -B enum16deg.py ../enum/smp-A-L10.txt ../enum/deg-A-L10.jsonl 6 12 4 ) > ../enum/side4-d6.log 2>&1 &
wait
