#!/bin/bash
# degree 6 on the samples of levels 11, 10 and 9 of the variant (threshold 1/5, first point of least degree), side by side:
# 4 + 3 + 3 single-thread processes, up to 3.2, 2.2 and 1.4 GB a process (about 24 GB in all)
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=1/5
$P -B enum16deg.py ../enum/smp-V-L11.txt ../enum/deg-V-L11.jsonl 6 12 4 > ../enum/side8-d6-L11.log 2>&1 &
$P -B enum16deg.py ../enum/smp-V-L10.txt ../enum/deg-V-L10.jsonl 6 12 3 > ../enum/side8-d6-L10.log 2>&1 &
$P -B enum16deg.py ../enum/smp-V-L09.txt ../enum/deg-V-L09.jsonl 6 12 3 > ../enum/side8-d6-L09.log 2>&1 &
wait
