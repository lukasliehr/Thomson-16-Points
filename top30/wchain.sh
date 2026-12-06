#!/bin/bash
# usage: wchain.sh GIB THREADS FROM UNTIL NAME [NAME ...]        (on the server; started detached)
#        FROM, UNTIL: times of today as HHMM (0750, 0920), or +N for N minutes after the start (+0, +240)
#
# A chain of cells for a window in which the enumeration holds little memory (see window.sh): the named cells are
# solved ONE AFTER THE OTHER, each by its own call of window.sh GIB THREADS NAME, so each runs under the guard of
# window.sh (ended when the account holds GIB or more).  Before each cell the chain waits until the time FROM has
# come and there is room by the rule of window.sh (what the account holds, plus 14 for the cell, plus 12, at most
# GIB); a cell that has not been started by the time UNTIL is not started, and the chain ends.  After each cell it
# waits 300 seconds (queue.sh looks again 240 seconds after a start of its own), so that queue.sh, which starts a cell of its own only when fewer than its number of cells of
# top30 run, gets its turn first.  NAME as for window.sh (sym:NAME: solved with tbsym.py).  Log: logs/queue.log
# (lines "chain: ...").  It starts nothing itself: every start is made, and can be refused, by window.sh.
lim=${1:?GIB}; thr=${2:?THREADS}; from=${3:?FROM}; until=${4:?UNTIL}; shift 4
cd ~/Extrapolation/N16/top30 || exit 1
say() { echo "$(date '+%m-%d %H:%M:%S') chain: $*" >> logs/queue.log; }
mine() { ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576 + 0.999}'; }
# FROM and UNTIL: HHMM of today, or +N: N minutes after the start of this script (use +N when the window runs past midnight)
t_start=$(date +%s)
abs() { case "$1" in +*) echo $(( t_start + 60 * ${1#+} )) ;; *) date -d "today ${1:0:2}:${1:2:2}" +%s ;; esac; }
now() { date +%s; }
from=$(abs "$from"); until=$(abs "$until")
say "started (pid $$): from $(date -d @$from +%H:%M) until $(date -d @$until "+%d %b %H:%M"), limit $lim GiB, $thr threads: $*"
for n in "$@"; do
  b=${n#sym:}
  if [ "$n" != "$b" ]; then r=rec/$b.sym.json; else r=rec/$b.json; fi
  [ -s "$r" ] && { say "$b has a record: skipped"; continue; }
  while :; do
    t=$(now)
    [ "$t" -ge "$until" ] && { say "$b not started: it is past $(date -d @$until +%H:%M); the chain ends"; exit 0; }
    [ -e QSTOP.chain ] && { say "file QSTOP.chain: the chain ends"; exit 0; }
    if [ "$t" -ge "$from" ] && [ $(( $(mine) + 14 + 12 )) -le "$lim" ]; then break; fi
    sleep 20
  done
  bash window.sh "$lim" "$thr" "$n"
  sleep 300
done
say "chain done"
