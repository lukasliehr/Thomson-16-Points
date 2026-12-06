#!/bin/bash
# usage: patch8.sh THETA TAG PROCS SIZES STATES.jsonl [STATES.jsonl ...]      (paths relative to ~/Extrapolation/N16)
# Test of a sharper degree on small patterns (floating point; nothing here is a certificate): the local patches with
# SIZES (for instance 5,6,7) points of the kept states in the files (run/enum16-side/patches.py) are solved with
# degree 8 at the contact threshold THETA, PROCS at a time, nice 19.  Files: enum/patch-TAG.txt (keys),
# enum/patch-TAG.jsonl (solves), enum/patch-TAG.log.  Solves that are in the .jsonl already are skipped.  Then:
#   python3 run/enum16-side/d8cover.py rec/enum16/solves.jsonl,enum/patch-TAG.jsonl THETA 8 7 STATES.jsonl ...
# counts the states that contain a patch which degree 8 excludes.
th=$1; tag=$2; p=$3; sizes=$4; shift 4
cd ~/Extrapolation/N16 || exit 1
python3 run/enum16-side/patches.py rec/enum16/solves.jsonl$([ -s enum/patch-$tag.jsonl ] && echo ,enum/patch-$tag.jsonl) "$th" 8 "$sizes" enum/patch-$tag.txt "$@" >> enum/patch-$tag.log 2>&1
echo "$(date) $(wc -l < enum/patch-$tag.txt) patches to solve with degree 8 at theta $th, $p at a time" >> enum/patch-$tag.log
cd src
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 ENUM16_THETA=$th
nice -n 19 ~/N16/env/py/bin/python -B enum16deg.py ../enum/patch-$tag.txt ../enum/patch-$tag.jsonl 8 12 $p >> ../enum/patch-$tag.log 2>&1
echo "$(date) done" >> ../enum/patch-$tag.log
