#!/bin/bash
# One-off of 29 November, 22:25: starts the random part at theta = 1/4 with real solves of degree 6 (thinT25: the random
# part of the forecast run thinP25, levels 8 to 10, two degrees, the second one selectively; it keeps the solutions of
# its excluding solves) as soon as the forecast run thinP30 has finished its level 16 and so has freed its cores, or
# after two hours at the latest; 6 processes and a cap of 9 GB while the check with 13 points holds 57 GB.  Why: the forecast uses the same margins at every threshold and is lower against the
# truth at 3/10 than at 1/5 (8.3 of STRATEGY.md), so the thresholds are compared on real solves.
cd ~/Extrapolation/N16 || exit 1
L=enum/queue-t25.log
echo "$(date) waiting for level 16 of thinP30" >> $L
i=0
until grep -q "level 16 done" enum/thinP30/run.log || grep -q "without the line" enum/after-thinP30.log 2>/dev/null || [ $i -ge 240 ]; do sleep 30; i=$((i+1)); done
echo "$(date) starting thinT25 (thinP30: $(grep -c 'level 16 done' enum/thinP30/run.log) line(s) 'level 16 done')" >> $L
env ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol run/enum16-side/scan2.sh T25 1/4 6 10 7:1.0,8:0.085,9:0.5 --tau-lo -0.04 --tau-hi -0.02 --mem-gb 9 >> $L 2>&1
