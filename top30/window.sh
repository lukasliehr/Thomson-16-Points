#!/bin/bash
# usage: window.sh GIB THREADS NAME [NAME ...]          (on the server; started detached)
#
# Runs the named cells of top30 AT ONCE, outside the rules of queue.sh, for a window in which the enumeration holds
# little memory (the first hours of a level, when it solves at degree 4: about 22 GB at level 10), and ends ALL of
# them as soon as the processes of the account together hold GIB or more: the window has closed, the enumeration
# needs its memory (its solves of degree 6 have begun).  The supervisor of the enumeration ends the enumeration at 114
# GiB, so GIB must be well below that (104).  Add up before starting: what the account holds now, plus 14 GB for each
# cell named, must stay 12 below GIB (the script refuses a cell otherwise).  NAME: a file top30/cfg/NAME.json solved with runcell.py; sym:NAME: the
# same solved with tbsym.py (as in queue.sh).  queue.sh counts these cells among the cells of top30 that run and so
# starts nothing new while they run.  Log: logs/queue.log (lines "window: ...").  Floating point; no certificate.
lim=${1:?GIB}; thr=${2:?THREADS}; shift 2
cd ~/Extrapolation/N16/top30 || exit 1
say() { echo "$(date '+%m-%d %H:%M:%S') window: $*" >> logs/queue.log; }
mine() { ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576 + 0.999}'; }
pids=(); k=0
for n in "$@"; do
  sym=0; case "$n" in sym:*) sym=1; n=${n#sym:} ;; esac
  if [ $sym = 1 ]; then r=rec/$n.sym.json; else r=rec/$n.json; fi
  [ -s "$r" ] && { say "$n has a record: skipped"; continue; }
  if ps -u "$(id -un)" -o args= | grep -q "top30/cfg/$n\.json"; then say "$n is being solved by another process: skipped"; continue; fi
  g=$(mine)
  # room: after this cell has grown to its 14 GB at least 12 GiB must remain below GIB (in the degree-4 phase of level
  # 10 the memory of the enumeration moved by 2 GiB at most; the guard below is what protects the enumeration)
  if [ $(( g + 14 * k + 14 + 12 )) -gt "$lim" ]; then say "$n not started: $g GiB in all and $k cells of this window growing"; continue; fi
  if [ $sym = 1 ]; then THREADS=$thr setsid nohup bash runsym.sh "$n" > /dev/null 2>&1 < /dev/null &
  else setsid nohup bash runu.sh "$n" "$thr" > /dev/null 2>&1 < /dev/null &
  fi
  pids+=($!); k=$((k + 1))
  say "started $n (session $!, $thr threads); $g GiB in all before this window's cells"
done
while :; do
  n=0; for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && n=$((n + 1)); done
  [ $n = 0 ] && break
  g=$(mine)
  if [ "$g" -ge "$lim" ]; then
    say "MEMORY: $g GiB in all: the window has closed; ending the $n cells of this window that still run"
    for p in "${pids[@]}"; do kill $(ps -s "$p" -o pid= | tr '\n' ' ') 2>/dev/null; done
    break
  fi
  sleep 5
done
say "window done"
