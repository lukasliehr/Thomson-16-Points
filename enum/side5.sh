#!/bin/bash
# side checks: least energies for all live states of level 11 (2 threads); degree 6 on the sample of level 11 after the
# degree-6 job of level 10 has ended (3 threads, 3.5 GB each)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
( nice -n 19 $P -B enum16orc.py --file ../enum/all-A-L11.txt --out ../enum/orc-A-L11.jsonl --procs 2 --starts 40 ) > ../enum/side5-orc.log 2>&1 &
( while ps -u lukas -o args | grep -q "[e]num16deg.py ../enum/smp-A-L10.txt"; do sleep 30; done; $P -B enum16deg.py ../enum/smp-A-L11.txt ../enum/deg-A-L11.jsonl 6 12 3 ) > ../enum/side5-d6.log 2>&1 &
wait
