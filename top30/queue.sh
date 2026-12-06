#!/bin/bash
# usage: queue.sh MAXPAR NAME [NAME ...]          (on the server; started detached)
# NAME: a file top30/cfg/NAME.json, solved with runcell.py (runu.sh); sym:NAME: the same solved with tbsym.py
# (runsym.sh; for a cell that an automorphism maps to itself; record rec/NAME.sym.json).
# Runs pilot cells without symmetry (runu.sh, 14 GB each) one after the other, at most MAXPAR at a time, next to the
# enumeration, and yields to it.  A pilot is started only if all three hold:
#   (1) what the running level of the enumeration may hold at its peak (the smaller of its cap --mem-gb and its pool
#       times the size of one solve of that level, plus 3 GB; read from the command line of its master), the cells of
#       top30 that run (whoever started them: 14 GB reckoned for each runcell.py and for each tbsym.py on a file of
#       top30/cfg, where a slab with two automorphisms reached 12.4 GB; for each symcert2.py, which solves the same
#       program, SYM_START_GB in its first 15 minutes and SYM_GB after that, both 14 by default; measured on a slab
#       with two automorphisms: 11.1 GB at the start, 6.0 to 6.4 GB during the solve) and the new pilot
#       stay within LIMIT_GIB (default
#       106).  Between two levels, when there is no
#       master, nothing is started.  This rule does not look at the memory in use: that dips and ramps (a pilot
#       started in a dip on 1 December, 04:36, brought the account to 109 GiB);
#   (2) the cells of top30 that run and the new one stay within BUDGET_GIB (default 56);
#   (3) all processes of the account together hold at most START_GIB - 15 now (default 108 - 15).
# If the account holds KILL_GIB (default 110) or more, the pilot started last is ended (the supervisor of the
# enumeration ends the enumeration at 114: a pilot must go first).  The file top30/QSTOP ends the queue (running pilots
# go on).  THREADS (default 1): threads of each pilot; THREADS_SYM (default THREADS): of each cell with a symmetry.
# ENUM (default T30): the run whose supervisor is read.
# The cells are started first fit: see the loop.  Log: top30/logs/queue.log.  Floating point; the certificates are made by
# runsym.sh (cells with a symmetry) and runcert.sh.
maxpar=$1; shift
cd ~/Extrapolation/N16/top30 || exit 1
START_GIB=${START_GIB:-108}; KILL_GIB=${KILL_GIB:-110}; BUDGET_GIB=${BUDGET_GIB:-56}; LIMIT_GIB=${LIMIT_GIB:-106}; THREADS=${THREADS:-1}
ENUM=${ENUM:-T30}
say() { echo "$(date '+%m-%d %H:%M:%S') $*" >> logs/queue.log; }
mine() { ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576 + 0.999}'; }
SYM_GB=${SYM_GB:-14}; SYM_START_GB=${SYM_START_GB:-$SYM_GB}; THREADS_SYM=${THREADS_SYM:-$THREADS}
planned() {                                    # GB reckoned for the cells of top30 that run now
  # runcell.py and tbsym.py: 14 each.  symcert2.py: SYM_START_GB in its first 15 minutes (the reduction of the program
  # holds dense matrices: 11.1 GB measured), SYM_GB after that (the solve: 6.0 to 6.4 GB measured)
  ps -u "$(id -un)" -o comm=,etimes=,args= | awk -v s="$SYM_GB" -v s0="$SYM_START_GB" '$1 ~ /^python/ && /top30\/runcell.py/ {a++} $1 ~ /^python/ && /tbsym.py ..\/top30\/cfg/ {b++} $1 ~ /^python/ && /symcert2.py ..\/top30\/cfg/ {if ($2 < 900) c0++; else c++} END {print 14 * a + 14 * b + s * c + s0 * c0}'
}
reserved() {                                   # GB that the running level of the enumeration may hold; 999: unknown
  local st L pid cl cap pool
  # RESERVED_GB in the environment replaces the reading of the master: for the time when no enumeration runs (after
  # level 16: RESERVED_GB=0), since without a master nothing would be started
  if [ -n "$RESERVED_GB" ]; then echo "$RESERVED_GB"; return; fi
  st=$(cat ../enum/campaign-$ENUM/status 2>/dev/null)
  L=$(echo "$st" | sed -n 's/.* level \([0-9][0-9]*\) master \([0-9][0-9]*\) .*/\1/p')
  pid=$(echo "$st" | sed -n 's/.* level \([0-9][0-9]*\) master \([0-9][0-9]*\) .*/\2/p')
  if [ -z "$pid" ] || [ ! -r /proc/$pid/cmdline ]; then echo 999; return; fi
  cl=$(tr '\0' ' ' < /proc/$pid/cmdline)
  case "$cl" in *enum16run.py*) ;; *) echo 999; return ;; esac
  cap=$(echo "$cl" | sed -n 's/.*--mem-gb \([0-9.][0-9.]*\).*/\1/p')
  pool=$(echo "$cl" | sed -n 's/.*--threads \([0-9][0-9]*\).*/\1/p')
  if [ -z "$cap" ] || [ -z "$pool" ] || [ -z "$L" ]; then echo 999; return; fi
  # The cap that counts is the one of levels.conf, not a smaller one that the supervisor gave the master because
  # cells of the top held memory when the level started (it takes "available - 17" then): otherwise the queue would
  # fill the room that the enumeration is meant to get back at its next start (touch RECONF), for the whole level.
  local conf
  conf=$(sed -n "s/^PROCS\[$L\]=.*MEM\[$L\]=\([0-9][0-9]*\).*/\1/p" ../enum/campaign-$ENUM/levels.conf 2>/dev/null | head -n 1)
  if [ -n "$conf" ] && [ "$(awk -v a="$conf" -v b="$cap" 'BEGIN {print (a > b) ? 1 : 0}')" = 1 ]; then cap=$conf; fi
  awk -v L="$L" -v cap="$cap" -v pool="$pool" 'BEGIN {
    split("1.4 2.3 3.3 5.1 6.9 8.9 10.9 12.8", z, " "); sz = (L >= 9 && L <= 16) ? z[L - 8] : 12.8
    r = pool * sz; if (cap < r) r = cap; printf "%d", r + 3 + 0.999 }'
}
pids=()
alive() { local n=0 p; for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && n=$((n + 1)); done; echo $n; }
guard() {
  local g; g=$(mine)
  if [ "$g" -ge "$KILL_GIB" ]; then
    local i p
    for ((i = ${#pids[@]} - 1; i >= 0; i--)); do
      p=${pids[$i]}
      if kill -0 "$p" 2>/dev/null; then
        say "MEMORY: $g GiB in all: ending the pilot started last (session $p)"
        kill $(ps -s "$p" -o pid= | tr '\n' ' ') 2>/dev/null
        sleep 20; return
      fi
    done
  fi
}
say "queue started (pid $$): at most $maxpar at a time, limit $LIMIT_GIB GB, budget $BUDGET_GIB GB, start below $START_GIB GiB, $THREADS threads: $*"
# First fit (1 December, 10:05): at every look the cells that are left are gone through in the order given, and the
# first one that has no record, is not being solved and fits by the rules above is started.  A cell that does not
# fit (one without symmetry, 14 GB, while two of them run) no longer holds back the smaller ones behind it; it is
# still the first to be started when there is room for it.
pending=("$@")
while [ ${#pending[@]} -gt 0 ]; do
  [ -f QSTOP ] && { say "file QSTOP: the queue ends"; exit 0; }
  guard
  started=0; rest=()
  pl=$(planned); res=$(reserved); al=$(alive); g=$(mine); running=$(ps -u "$(id -un)" -o args=)
  for n0 in "${pending[@]}"; do
    if [ $started = 1 ]; then rest+=("$n0"); continue; fi
    sym=0; n=$n0; case "$n" in sym:*) sym=1; n=${n#sym:} ;; esac
    if [ $sym = 1 ]; then r=rec/$n.sym.json; sz=$SYM_START_GB; else r=rec/$n.json; sz=14; fi
    if [ -s "$r" ]; then say "$n has a record: skipped"; continue; fi
    if grep -q "top30/cfg/$n\.json" <<< "$running"; then say "$n is being solved by another process: skipped"; continue; fi
    if [ "$al" -lt "$maxpar" ] && [ $(( res + pl + sz )) -le "$LIMIT_GIB" ] && [ $(( pl + sz )) -le "$BUDGET_GIB" ] && [ $(( g + sz + 1 )) -le "$START_GIB" ]; then
      if [ $sym = 1 ]; then THREADS=$THREADS_SYM setsid nohup bash runsym.sh "$n" > /dev/null 2>&1 < /dev/null &
      else setsid nohup bash runu.sh "$n" "$THREADS" > /dev/null 2>&1 < /dev/null &
      fi
      pids+=($!)
      say "started $n (session $!, $([ $sym = 1 ] && echo $THREADS_SYM || echo $THREADS) threads); $g GiB in all before it; reckoned: enumeration $res GB, cells of top30 $pl GB before it; ${#pending[@]} cells were left"
      started=1
    else
      rest+=("$n0")
    fi
  done
  pending=("${rest[@]}")
  if [ $started = 1 ]; then sleep 240; else sleep 30; fi     # after a start: let the cell reach its size before the next decision
done
while [ "$(alive)" -gt 0 ]; do guard; sleep 30; done
say "queue done"
