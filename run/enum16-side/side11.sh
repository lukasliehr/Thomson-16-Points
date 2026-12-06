#!/bin/bash
# usage: side11.sh RUN THETA TAG PROCS [N=150] [LEVEL=7]
# Degree 6 and least energies on a sample of N kept states of a level of a run with the contact threshold THETA
# (threshold scan of 29 November).  Files in enum/: smp-TAG-L<k>.txt, deg-TAG-L<k>.jsonl, orc-TAG-L<k>.jsonl.
# PROCS single-thread processes for degree 6 and 3 for the least energies, all at nice 19.
run=$1; th=$2; tag=$3; p=$4; n=${5:-150}; lv=$(printf %02d ${6:-7})
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=$th
$P -B enum16sum.py sample ../rec/enum16/$run ${6:-7} $n ../enum/smp-$tag-L$lv.txt 5
( nice -n 19 $P -B enum16orc.py --file ../enum/smp-$tag-L$lv.txt --out ../enum/orc-$tag-L$lv.jsonl --procs 3 --starts 40 ) > ../enum/side11-orc-$tag-L$lv.log 2>&1 &
nice -n 19 $P -B enum16deg.py ../enum/smp-$tag-L$lv.txt ../enum/deg-$tag-L$lv.jsonl 6 12 $p > ../enum/side11-d6-$tag-L$lv.log 2>&1
wait
