#!/bin/bash
# One-off of 30 November, 02:50 (log enum/seq-0250.log).  In this order, each step after the one before has ended:
#  1. thinT25 (real run at theta = 1/4, level 10) is stopped gently; its level 10 can be finished later with the command
#     in STATE.md (the threshold was chosen without it).
#  2. the complete level 8 at theta = 3/10 is started on its cores (run T30: complete levels up to 7 exist; two degrees,
#     the settings of the random parts; 12 processes, 11 GB; the solutions of the excluding solves are kept).
#  3. thinT30 (levels 11 to 13 on the random part) is stopped gently and started again with a cap of 80 GB in place of 64.
# Caps after it: thinT30 80 + T30 11 + thinP30b 8 + the experiment gap6 8 = 107 GB (limit 115).
cd ~/Extrapolation/N16 || exit 1
L=enum/seq-0250.log
echo "$(date) start" >> $L
bash run/enum16-side/restart.sh thinT25 env ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol run/enum16x.sh T30 12 8 --theta 3/10 --root-mindeg --D2 6 --tau-lo -0.04 --tau-hi -0.02 --mincap 7 --postcap 8 --mem-gb 11 >> $L 2>&1
echo "$(date) thinT25 stopped, complete level 8 of T30 started: $(tail -n 1 enum/restart-thinT25.log)" >> $L
bash run/enum16-side/restart.sh thinT30 env ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol run/enum16-side/scan2.sh T30 3/10 32 13 7:1.0,8:0.07,9:0.5 --tau-lo -0.04 --tau-hi -0.02 --mem-gb 80 --big-threads 4 --big-gb 4.5 >> $L 2>&1
echo "$(date) thinT30 started again with 80 GB: $(tail -n 1 enum/restart-thinT30.log)" >> $L
echo "done $(date)" >> $L
