#!/bin/bash
# One-off (30 November 2026, about 06:50; log enum/seq-0650.log).  When thinT30 has finished its level 11:
#   1. the files of that level are kept as they are in rec/enum16/thinT30/pass1-L11/ (the run of 02:03 to about 06:50,
#      with the limit --tau-lo -0.04 at every size);
#   2. the run is stopped (it has just begun level 12; a gentle stop) and started again with
#      * level 11 decided once more from the solves on record (--redo-from 11), now without a limit at 11 points: the
#        candidates that were kept without a solve of degree 6 (15 by the dry run of 06:16) are solved, and only what
#        degree 6 keeps is extended; from 12 points on the limit is -0.05 (STRATEGY.md 8.4: the gain of degree 6 over
#        degree 4 grows with the number of points);
#      * 42 cores and a cap of 94 GB, two threads for a solve of 3 GB and more, three for 6.5 GB and more: 18 solves of
#        degree 6 with 12 points at a time (two threads each) instead of 8 (four threads each), and 13 with 13 points
#        (three threads each).
# A later restart of thinT30 must NOT carry --redo-from 11 (it would decide the levels 11 to 13 again from the record and
# write level files that count only the solves of that session).
cd ~/Extrapolation/N16 || exit 1
L=enum/seq-0650.log
p=$(cat enum/thinT30/run.pid)
echo "$(date) waiting for level 11 of thinT30 (pid $p)" >> $L
until grep -q "level 11 done" enum/thinT30/run.log; do
  kill -0 "$p" 2>/dev/null || { echo "$(date) the master of thinT30 is gone before level 11 was done; nothing started" >> $L; exit 1; }
  sleep 3
done
mkdir -p rec/enum16/thinT30/pass1-L11
cp -p rec/enum16/thinT30/states-L11.jsonl rec/enum16/thinT30/cands-L11.jsonl rec/enum16/thinT30/level-L11.json rec/enum16/thinT30/pass1-L11/ >> $L 2>&1
echo "$(date) $(grep 'level 11 done' enum/thinT30/run.log | tail -n 1 | cut -c1-250)" >> $L
bash run/enum16-side/restart.sh thinT30 env ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol run/enum16-side/scan2.sh T30 3/10 42 13 7:1.0,8:0.07,9:0.5 --tau-lo 8:-0.04,11:none,12:-0.05 --tau-hi -0.02 --mem-gb 94 --big-threads 3:2,6.5:3 --redo-from 11 >> $L 2>&1
echo "$(date) done" >> $L
