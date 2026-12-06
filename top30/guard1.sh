#!/bin/bash
# usage: guard1.sh PID [GIB=109]     (on the server, detached)
# Ends the one process PID (a cell of top30 started by hand, which queue.sh does not guard) when all processes of the
# account together hold GIB or more; ends itself when PID is gone.  The supervisor of the enumeration ends the
# enumeration at 114 GiB: a cell of top30 must go first.
pid=$1; lim=${2:-109}
cd ~/Extrapolation/N16/top30 || exit 1
while kill -0 "$pid" 2>/dev/null; do
  g=$(ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576 + 0.999}')
  if [ "$g" -ge "$lim" ]; then
    kill "$pid"
    echo "$(date '+%m-%d %H:%M:%S') guard1: $g GiB in all: ended the process $pid ($(tr '\0' ' ' < /proc/$pid/cmdline 2>/dev/null | cut -c1-120))" >> logs/queue.log
    break
  fi
  sleep 5
done
