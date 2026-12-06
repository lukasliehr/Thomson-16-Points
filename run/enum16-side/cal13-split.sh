#!/bin/bash
# One-off of 29 November, 21:07: the check with 13 points (side13.sh 3/10 P30 13 4 2: 41 patterns, four at a time,
# 47 minutes each) is split in two so that it ends in half the time.  A second instance of enum16deg.py takes the last 17
# keys of enum/cal-P30-L13.txt (files enum/cal-P30-L13b.*); the first instance works through the list in order and is
# ended by this script as soon as it has written 24 results (the 17 keys after that belong to the second instance).
# Both result files are read together:
#   python3 run/enum16-side/fcheck.py margin rec/enum16/solves.jsonl,enum/cal-P30-L13.jsonl,enum/cal-P30-L13b.jsonl 3/10 13 -0.03
cd ~/Extrapolation/N16 || exit 1
L=enum/cal13-split.log
tail -n 17 enum/cal-P30-L13.txt > enum/cal-P30-L13b.txt
echo "$(date) second instance: $(wc -l < enum/cal-P30-L13b.txt) keys, 4 at a time, 2 threads each" >> $L
( cd src; export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=2 ENUM16_THETA=3/10
  nice -n 19 ~/N16/env/py/bin/python -B enum16deg.py ../enum/cal-P30-L13b.txt ../enum/cal-P30-L13b.jsonl 6 12 4 0 5 2 >> ../enum/cal-P30-L13b.log 2>&1
  echo "$(date) second instance done" >> ../$L ) &
until [ "$(wc -l < enum/cal-P30-L13.jsonl)" -ge 24 ]; do
  pgrep -f "[e]num16deg.py ../enum/cal-P30-L13.txt" > /dev/null || { echo "$(date) first instance is gone with $(wc -l < enum/cal-P30-L13.jsonl) results" >> $L; wait; exit 0; }
  sleep 20
done
P=$(pgrep -f "[e]num16deg.py ../enum/cal-P30-L13.txt" | head -n 1)
if [ -n "$P" ]; then
  C=$(pgrep -P "$P" | tr "\n" " ")
  kill "$P"; sleep 3
  for c in $C; do kill -0 "$c" 2>/dev/null && kill "$c"; done
  echo "$(date) first instance (pid $P) ended after $(wc -l < enum/cal-P30-L13.jsonl) results" >> $L
fi
wait
