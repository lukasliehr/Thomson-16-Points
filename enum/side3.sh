#!/bin/bash
# side checks (10 threads): degree 6 and least energies on uniform samples of the kept states of levels 8 and 9 (run thinA);
# degree 8 on the sample of level 7
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
( for k in 08 09; do nice -n 19 $P -B enum16orc.py --file ../enum/smp-A-L$k.txt --out ../enum/orc-A-L$k.jsonl --procs 2 --starts 24; done ) > ../enum/side3-orc.log 2>&1 &
( for k in 08 09; do $P -B enum16deg.py ../enum/smp-A-L$k.txt ../enum/deg-A-L$k.jsonl 6 12 6; done ) > ../enum/side3-d6.log 2>&1 &
( $P -B enum16deg.py ../enum/pats-L07.txt ../enum/deg-L07.jsonl 8 12 2 80 1 ) > ../enum/side3-d8.log 2>&1 &
wait
