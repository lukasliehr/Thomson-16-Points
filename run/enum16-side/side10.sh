#!/bin/bash
# degree 6 on samples of 60 kept states of the levels 8 and 7 of the variant (threshold 1/5, first point of least degree),
# after the degree-6 job of level 11 has ended (memory): 6 single-thread processes, up to 0.9 GB each; least energies for
# the sample of level 7 (2 threads).  About 3 CPU-hours.
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=1/5
while ps -u lukas -o args | grep -q "[e]num16deg.py ../enum/smp-V-L11.txt"; do sleep 30; done
$P -B enum16sum.py sample ../rec/enum16/thinMC20 8 60 ../enum/smp-V-L08.txt 5
$P -B enum16sum.py sample ../rec/enum16/MC20 7 60 ../enum/smp-V-L07.txt 5
( nice -n 19 $P -B enum16orc.py --file ../enum/smp-V-L07.txt --out ../enum/orc-V-L07.jsonl --procs 2 --starts 40 ) > ../enum/side10-orc.log 2>&1 &
$P -B enum16deg.py ../enum/smp-V-L08.txt ../enum/deg-V-L08.jsonl 6 12 6 > ../enum/side10-d6-L08.log 2>&1
$P -B enum16deg.py ../enum/smp-V-L07.txt ../enum/deg-V-L07.jsonl 6 12 6 > ../enum/side10-d6-L07.log 2>&1
wait
