#!/bin/bash
# One-off of 29 November, 20:10: when the run U30 (degree 8 as the second degree, complete levels) has finished its
# level 6, it is stopped before the expensive level 7, and its cores go to the test of degree 8 on the local patches
# of the kept states of the levels 10 to 12 of the forecast at theta = 3/10 (patch8.sh).  Why: the patterns that U30
# excludes up to 6 points occur in 30 % of the kept states of level 6, in 3 % of those of level 8 and in none of
# those of the levels 10 and 12 (d8cover.py), so the store of level 7 would not reach the levels where the cost is;
# the patches of the upper states themselves are the direct test, at a fifth of the cost.
cd ~/Extrapolation/N16 || exit 1
L=enum/u30-then-patch.log
until grep -q "level 6 done" enum/U30/run.log || ! kill -0 "$(cat enum/U30/run.pid)" 2>/dev/null; do sleep 20; done
echo "$(date) U30: $(grep -c 'level 6 done' enum/U30/run.log) line(s) 'level 6 done'; stopping it" >> $L
bash run/enum16-side/restart.sh U30
echo "$(date) starting the patch test" >> $L
bash run/enum16-side/patch8.sh 3/10 P30 10 5,6,7 rec/enum16/thinP30/states-L10.jsonl rec/enum16/thinP30/states-L11.jsonl rec/enum16/thinP30/states-L12.jsonl
echo "$(date) patch test ended" >> $L
