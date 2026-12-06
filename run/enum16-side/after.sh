#!/bin/bash
# usage: after.sh RUN COMMAND ...
# Waits until the master process of the run enum/RUN is gone (the run has finished its last level, was stopped, or died)
# and then runs COMMAND; nothing is stopped.  Used to continue a run with a higher last level, or to start a queued run
# when another one has ended.  What it does is written to enum/after-RUN.log.
#   after.sh thinP30 run/enum16-side/scan3.sh P30 3/10 10 16 7:1.0,8:0.07,9:0.5 --mem-gb 24
# If the log of RUN does not end with the line "finished" (it was stopped or it died), COMMAND is NOT run.
run=$1; shift
cd ~/Extrapolation/N16 || exit 1
L=enum/after-$run.log
p=$(cat enum/$run/run.pid 2>/dev/null)
echo "$(date) waiting for $run (pid $p)" >> $L
while [ -n "$p" ] && kill -0 "$p" 2>/dev/null; do sleep 15; done
if tail -n 1 enum/$run/run.log | grep -q " finished"; then
  echo "$(date) $run has finished; running: $*" >> $L
  "$@" >> $L 2>&1
else
  echo "$(date) $run ended without the line finished; nothing started.  Last line: $(tail -n 1 enum/$run/run.log | cut -c1-200)" >> $L
fi
