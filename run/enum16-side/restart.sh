#!/bin/bash
# usage: restart.sh RUN [COMMAND ...]
# Stops the run enum/RUN gently (file STOP: its master waits for the running solves and ends), waits until the master
# process is gone, and then runs COMMAND (the start command of the run with other numbers of processes, for instance).
# Without COMMAND the run is only stopped.  What it does is written to enum/restart-RUN.log.
# The launcher run/enum16x.sh refuses to start a run whose master is alive: that is why this script waits for the pid.
#   restart.sh U30 run/enum16x.sh U30 16 7 --theta 3/10 --root-mindeg --D2 8 --mem-gb 30 --big-threads 2 --big-gb 3
run=$1; shift
cd ~/Extrapolation/N16 || exit 1
L=enum/restart-$run.log
p=$(cat enum/$run/run.pid 2>/dev/null)
if [ -n "$p" ] && kill -0 "$p" 2>/dev/null; then
  touch enum/$run/STOP
  echo "$(date) asked $run (pid $p) to stop" >> $L
  while kill -0 "$p" 2>/dev/null; do sleep 5; done
  echo "$(date) pid $p is gone" >> $L
else
  echo "$(date) $run was not running" >> $L
fi
if [ $# -gt 0 ]; then
  echo "$(date) running: $*" >> $L
  "$@" >> $L 2>&1
fi
