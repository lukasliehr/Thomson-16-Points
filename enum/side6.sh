#!/bin/bash
# side checks for level 12 of the main run: least energies for all live states (2 threads); degree 6 on a sample of 36
# states (5 threads, about 4.5 GB each)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
( nice -n 19 $P -B enum16orc.py --file ../enum/all-A-L12.txt --out ../enum/orc-A-L12.jsonl --procs 2 --starts 40 ) > ../enum/side6-orc.log 2>&1 &
( $P -B enum16deg.py ../enum/smp-A-L12.txt ../enum/deg-A-L12.jsonl 6 12 5 ) > ../enum/side6-d6.log 2>&1 &
wait
