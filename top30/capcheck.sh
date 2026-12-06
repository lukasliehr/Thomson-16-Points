#!/bin/bash
# usage: capcheck.sh          (on the server; prints one or two lines)
# The memory cap of the running level of the enumeration against the cap that levels.conf gives it.  When a level
# starts while cells of the top hold memory, the supervisor gives the master less ("available - 17 GB"), for as long
# as that master runs.  The enumeration gets its full cap back at its next start: touch enum/campaign-T30/RECONF
# (the level stops gently and starts again within minutes).  Do that when this script says so, which is when the
# cap is more than 10 GB below levels.conf AND the level is close to, or in, its phase of degree 6 (in the phase of
# degree 4 the cap does not matter and the windows are in use).
cd ~/Extrapolation/N16 || exit 1
st=$(cat enum/campaign-T30/status 2>/dev/null)
L=$(echo "$st" | sed -n 's/.* level \([0-9][0-9]*\) master \([0-9][0-9]*\) .*/\1/p'); pid=$(echo "$st" | sed -n 's/.* level \([0-9][0-9]*\) master \([0-9][0-9]*\) .*/\2/p')
[ -n "$pid" ] && [ -r /proc/$pid/cmdline ] || { echo "no master of the enumeration is running (between two levels, or stopped)"; exit 0; }
cap=$(tr '\0' ' ' < /proc/$pid/cmdline | sed -n 's/.*--mem-gb \([0-9.][0-9.]*\).*/\1/p')
conf=$(sed -n "s/^PROCS\[$L\]=.*MEM\[$L\]=\([0-9][0-9]*\).*/\1/p" enum/campaign-T30/levels.conf | head -n 1)
n4=$(echo "$st" | sed -n "s/.*queued {[^}]*'$L': \([0-9][0-9]*\).*/\1/p"); n4=${n4:-0}
top=$(ps -u "$(id -un)" -o rss=,args= | grep "top30/cfg" | awk '{s += $1} END {printf "%d", s / 1048576}')
echo "level $L: the master has the cap $cap GB, levels.conf gives $conf GB; requests of degree 4 still queued: $n4; cells of the top hold $top GiB"
if [ "$(awk -v a="$conf" -v b="$cap" 'BEGIN {print (a - b > 10) ? 1 : 0}')" = 1 ]; then
  if [ "$n4" -lt 3000 ]; then echo "ADVICE: the cap is low and the phase of degree 6 is near or running: touch ~/Extrapolation/N16/enum/campaign-T30/RECONF (best when the cells of the top that are not started by the queue have ended)"
  else echo "the cap is low, but the level is in its phase of degree 4: nothing to do yet; run this again when fewer than 3000 requests of degree 4 are queued"; fi
fi
