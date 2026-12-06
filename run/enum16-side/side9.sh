#!/bin/bash
# after level 12 of the variant (threshold 1/5, first point of least degree): least energies for all its live states
# (2 threads) and degree 6 on a sample of 30 of them (5 threads, 4.9 GB each), the latter once the degree-6 job of
# level 10 has ended (memory)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=1/5
while ! grep -q "level 12 done" ../enum/thinMC20/run.log; do sleep 30; done
sleep 20
$P -B enum16sum.py sample ../rec/enum16/thinMC20 12 100000 ../enum/all-V-L12.txt
$P -B enum16sum.py sample ../rec/enum16/thinMC20 12 30 ../enum/smp-V-L12.txt 5
( nice -n 19 $P -B enum16orc.py --file ../enum/all-V-L12.txt --out ../enum/orc-V-L12.jsonl --procs 2 --starts 40 ) > ../enum/side9-orc.log 2>&1 &
( while ps -u lukas -o args | grep -q "[e]num16deg.py ../enum/smp-V-L10.txt"; do sleep 30; done; $P -B enum16deg.py ../enum/smp-V-L12.txt ../enum/deg-V-L12.jsonl 6 12 5 ) > ../enum/side9-d6.log 2>&1 &
wait
