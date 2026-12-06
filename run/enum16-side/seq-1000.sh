#!/bin/bash
# One-off (30 November 2026, about 10:00; log enum/seq-1000.log).  A guard for the memory limit of 115 GB during level
# 13 of thinT30.  Measured at 09:41: the 18 solves of degree 6 with 12 points hold 89.8 GB, the 24 idle workers of the
# pool of thinT30 another 10 to 12 GB (0.3 to 0.6 GB each after a large solve; the cap --mem-gb does not count them), and
# thinP30b 7 to 8 GB: 107 to 108 GB in all.  At level 13 the 13 solves with 13 points (7.2 GB each) hold 94 GB, the 29
# idle workers about 12 GB: with thinP30b that would be 113 to 114 GB.  So:
#   1. when thinT30 has finished its level 12, thinP30b is asked to stop (file STOP: its solves of at most six minutes
#      end, nothing on record is lost);
#   2. when thinT30 has ended with the line "finished" (its level 13 is its last), thinP30b is started again where it
#      stopped, with 24 processes and a cap of 30 GB (its solves with 12 points take 1.2 GB).
# If thinT30 ends in any other way, thinP30b is NOT started again; its command is in STATE.md.
cd ~/Extrapolation/N16 || exit 1
L=enum/seq-1000.log
p=$(cat enum/thinT30/run.pid)
echo "$(date) waiting for level 12 of thinT30 (pid $p)" >> $L
until grep -q "level 12 done" enum/thinT30/run.log; do
  kill -0 "$p" 2>/dev/null || { echo "$(date) the master of thinT30 is gone before level 12 was done; nothing done" >> $L; exit 1; }
  sleep 5
done
echo "$(date) $(grep 'level 12 done' enum/thinT30/run.log | tail -n 1 | cut -c1-250)" >> $L
bash run/enum16-side/restart.sh thinP30b >> $L 2>&1
echo "$(date) thinP30b is stopped: $(tail -n 1 enum/thinP30b/run.log | cut -c1-200)" >> $L
while kill -0 "$p" 2>/dev/null; do sleep 15; done
if tail -n 1 enum/thinT30/run.log | grep -q " finished"; then
  echo "$(date) thinT30 has finished; starting thinP30b again" >> $L
  run/enum16x.sh thinP30b 24 12 --theta 3/10 --root-mindeg --margins 5:-0.015,8:-0.025,9:-0.03 --base 7 --base-rec ../rec/enum16/P30 --thin 7:1.0,8:0.2,9:0.5,10:0.6,11:0.6 --salt b --mincap 7 --postcap 8 --mem-gb 30 >> $L 2>&1
else
  echo "$(date) thinT30 ended without the line finished; thinP30b NOT started.  Last line: $(tail -n 1 enum/thinT30/run.log | cut -c1-200)" >> $L
fi
echo "$(date) done" >> $L
