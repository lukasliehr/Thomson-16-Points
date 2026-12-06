#!/bin/bash
# usage: campaign.sh RUN FIRST [LAST=16]
#
# Supervisor of a complete run of the enumeration (src/enum16run.py, started through run/enum16x.sh), one level at a
# time.  It needs no terminal and no session of an assistant.  Start it detached, from anywhere:
#
#   ssh -n -f worldstream 'cd ~/Extrapolation/N16 && setsid nohup nice -n 19 bash run/enum16-side/campaign.sh T30 9 16 > /dev/null 2>&1 < /dev/null &'
#
# What it does.  For L = FIRST, ..., LAST (levels whose file rec/enum16/RUN/level-L<k>.json exists are passed over):
# it starts the run for level L with the settings of enum/campaign-RUN/levels.conf (read anew before every start, so
# they can be changed while a level runs), waits until the master process of the run has gone, and goes on to the
# next level when the level file exists.  A master that is running when the supervisor starts is adopted.  After each
# level it writes the row of the level and the check that the states of the candidate are among the kept states
# (starhit.py) to its log; if none is, it stops (file ALARM): a valid bound cannot exclude the cell of the candidate.
# It ends when a level leaves no state (file ENDED), after level LAST, or when it gives up (file ALARM).
# If a level cannot be started (no settings for it, or too little memory free) it says so in ALARM and tries again
# every ten minutes.
#
# Guards, every POLL seconds while a master runs:
#   memory   all processes of this user together above HARD_GIB, or less than AVAIL_GIB available on the machine:
#            the master is ended at once (its running solves are lost), the cap of the level is lowered by MEMSTEP GB
#            and the level is started again; after MAXHARD such events in one level the supervisor gives up.
#   disk     less than DISK_GIB free: the run is stopped gently (file STOP) and the supervisor gives up.
#   stall    no solve recorded for longer than the limit of the level (STALLSEC[L] in levels.conf; default 2 h up to
#            level 11, 3.5 h above: a solve ends itself after 3 h): the master is ended and the level started again.
# A master that ends without finishing its level and without the file STOP is started again, at most MAXRESTART
# times per level.  Before every new start the processes left in the session of the old master are ended (by
# process number): orphaned workers would hold memory that the cap of the new master does not count.
#
# Files in enum/campaign-RUN/:
#   levels.conf    the settings (see the example next to this script: campaign-levels.conf)
#   campaign.log   what the supervisor did, and a status line every ten minutes
#   status         one line, rewritten at every poll
#   ALARM          written when the supervisor gives up or sees something wrong: read it
#   ENDED          written when a level leaves no state
#   HOLD           create it: no level is started (or started again) while it exists
#   RECONF         create it: the run is stopped gently and started again with the settings of levels.conf
#   QUIT           create it: the supervisor ends at its next poll and leaves the run as it is
#   memcut-L<k>    GB taken off the cap of level k by the memory guard
# To stop everything gently:  touch enum/RUN/STOP  (the run ends when its running solves have ended, and the
# supervisor ends with it).  To continue: start the supervisor again with the same command.
#
# Floating point throughout, like the run itself: nothing here is a certificate.
RUN=${1:?usage: campaign.sh RUN FIRST [LAST]}; FIRST=${2:?first level}; LAST=${3:-16}
H=$HOME/Extrapolation/N16
cd "$H" || exit 1
C=enum/campaign-$RUN; W=enum/$RUN; REC=rec/enum16/$RUN
SOLVESFILE=${SOLVES:-$H/rec/enum16/solves.jsonl}
PY=$HOME/N16/env/py/bin/python
HARD_GIB=${HARD_GIB:-114}; AVAIL_GIB=${AVAIL_GIB:-4}; DISK_GIB=${DISK_GIB:-40}; MEMSTEP=${MEMSTEP:-8}
MAXRESTART=${MAXRESTART:-3}; MAXHARD=${MAXHARD:-3}; POLL=${POLL:-30}; PAUSE=${PAUSE:-60}
mkdir -p "$C"
LOG=$C/campaign.log

say() { echo "$(date '+%m-%d %H:%M:%S') $*" >> "$LOG"; }
alarm() { say "ALARM: $*"; echo "$(date '+%Y-%m-%d %H:%M:%S') $*" >> "$C/ALARM"; }
mine_gib() { ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576}'; }
avail_gib() { awk '/^MemAvailable:/ {printf "%d", $2 / 1048576}' /proc/meminfo; }
disk_gib() { df --output=avail -BG "$H" | tail -n 1 | tr -dc 0-9; }
mpid() { cat "$W/run.pid" 2>/dev/null; }
# the process whose number is in run.pid, if it is the master of this run (a number can be used again by another process)
alive_master() {
  local p; p=$(mpid)
  [ -n "$p" ] && [ -r "/proc/$p/cmdline" ] && tr '\0' ' ' < "/proc/$p/cmdline" | grep -q -- "enum16run.py --work $H/enum/$RUN "
}
wait_gone() {   # $1 = process number, $2 = seconds; then SIGKILL
  local p=$1 n=0
  while kill -0 "$p" 2>/dev/null && [ $n -lt "$2" ]; do sleep 1; n=$((n + 1)); done
  if kill -0 "$p" 2>/dev/null; then say "process $p did not end within $2 s: SIGKILL"; kill -9 "$p" 2>/dev/null; sleep 2; fi
}
cleanup_session() {   # $1 = process number of a master that has gone: end what is left in its session
  local p=$1 q
  [ -n "$p" ] || return 0
  q=$(ps -s "$p" -o pid= 2>/dev/null | tr '\n' ' ')
  [ -n "${q// /}" ] || return 0
  say "ending the processes left in the session of $p: $q"
  kill $q 2>/dev/null
  sleep 10
  q=$(ps -s "$p" -o pid= 2>/dev/null | tr '\n' ' ')
  if [ -n "${q// /}" ]; then say "still there after 10 s, SIGKILL: $q"; kill -9 $q 2>/dev/null; sleep 2; fi
}
read_conf() {
  PROCS=(); MEM=(); TPC=(); BIG=(); STALLSEC=(); COMMON=; SOLDIR=; STARCHAIN=
  [ -r "$C/levels.conf" ] || return 1
  . "$C/levels.conf"
}
start_level() {   # $1 = level
  local L=$1 LL p m t b cut a
  LL=$(printf %02d "$L")
  read_conf || { say "level $L: cannot read $C/levels.conf"; return 1; }
  p=${PROCS[$L]}; m=${MEM[$L]}; t=${TPC[$L]:-20}; b=${BIG[$L]:-1}
  if [ -z "$p" ] || [ -z "$m" ] || [ -z "$COMMON" ]; then say "level $L: no settings in $C/levels.conf"; return 1; fi
  cut=$(cat "$C/memcut-L$LL" 2>/dev/null || echo 0)
  m=$((m - cut))
  a=$(avail_gib)
  if [ $((a - 17)) -lt "$m" ]; then say "level $L: only $a GiB are available on the machine: cap $((a - 17)) GB in place of $m"; m=$((a - 17)); fi
  if [ "$m" -lt "${MINCAP:-20}" ]; then say "level $L: a cap of $m GB is too small to start"; return 2; fi
  say "level $L: starting with $p processes, cap $m GB, $t tasks per worker, threads by size $b"
  env ${SOLDIR:+ENUM16_SOLDIR=$SOLDIR} run/enum16x.sh "$RUN" "$p" "$L" $COMMON --mem-gb "$m" --big-threads "$b" --tasks-per-child "$t" >> "$LOG" 2>&1 \
    || say "level $L: the launcher did not start a master (see the line above)"
  return 0
}
guard_wait() {   # returns when the master has gone (WHY: empty, hard, stall, disk, reconf) or with WHY=quit
  local p t0 n=0 g a d ref age lim
  p=$(mpid); t0=$(date +%s); WHY=
  read_conf
  lim=${STALLSEC[$L]:-$([ "$L" -le 11 ] && echo 7200 || echo 12600)}
  while alive_master; do
    sleep "$POLL"; n=$((n + 1))
    if [ -f "$C/QUIT" ]; then WHY=quit; return; fi
    g=$(mine_gib); a=$(avail_gib); d=$(disk_gib)
    echo "$(date '+%Y-%m-%d %H:%M:%S') level $L master $p mine ${g}GiB avail ${a}GiB disk ${d}GiB load $(cut -d' ' -f1 /proc/loadavg) | $(tail -n 1 "$W/run.log" | cut -c1-260)" > "$C/status"
    if [ "$g" -ge "$HARD_GIB" ] || [ "$a" -lt "$AVAIL_GIB" ]; then
      say "level $L: MEMORY: the processes of this user hold $g GiB, $a GiB are available: ending the master $p at once"
      kill "$p" 2>/dev/null; WHY=hard; wait_gone "$p" 90; return
    fi
    if [ -z "$WHY" ]; then
      if [ "$d" -lt "$DISK_GIB" ]; then
        say "level $L: DISK: $d GiB free: stopping the run gently"; touch "$W/STOP"; WHY=disk
      elif [ -f "$C/RECONF" ]; then
        say "level $L: file RECONF: stopping the run gently to start it again with the settings of levels.conf"; touch "$W/STOP"; WHY=reconf
      else
        ref=$(stat -c %Y "$SOLVESFILE" 2>/dev/null || echo "$t0"); [ "$ref" -lt "$t0" ] && ref=$t0
        age=$(( $(date +%s) - ref ))
        if [ "$age" -gt "$lim" ]; then
          say "level $L: STALL: no solve was recorded for $age s (limit $lim): ending the master $p"
          kill "$p" 2>/dev/null; WHY=stall; wait_gone "$p" 90; return
        fi
      fi
    fi
    if [ $((n % 20)) -eq 0 ]; then say "level $L: mine $g GiB, available $a GiB, disk $d GiB, load $(cut -d' ' -f1 /proc/loadavg);$(tail -n 1 "$W/run.log" | cut -c15-230)"; fi
  done
}
after_level() {   # the row of the level, and the states of the candidate; returns 1 if the candidate is missing
  local n out
  say "level $L is done:$(grep "level $L done:" "$W/run.log" | tail -n 1 | cut -c15-420)"
  read_conf
  if [ -n "$STARCHAIN" ] && [ -s "$REC/states-L$LL.jsonl" ]; then
    out=$($PY -B run/enum16-side/starhit.py "$STARCHAIN" "$REC/states-L$LL.jsonl" 2>&1 | head -n 1)
    say "level $L: $out"
    n=$(echo "$out" | sed -n 's/.*of them states of X\*: \([0-9]*\);.*/\1/p')
    if [ -z "$n" ]; then say "level $L: the check of the states of the candidate gave no number (not an alarm; look at it)"
    elif [ "$n" -eq 0 ]; then alarm "level $L: NO state of the candidate is among the kept states. A valid bound cannot exclude it: something is wrong. Nothing more is started."; return 1; fi
  fi
  return 0
}

if [ -f "$C/campaign.pid" ] && kill -0 "$(cat "$C/campaign.pid")" 2>/dev/null && grep -q "campaign.sh" "/proc/$(cat "$C/campaign.pid")/cmdline" 2>/dev/null; then
  echo "a supervisor of $RUN is running: pid $(cat "$C/campaign.pid")"; exit 1
fi
echo $$ > "$C/campaign.pid"
rm -f "$C/QUIT"
L=$FIRST
while [ "$L" -le "$LAST" ] && [ -f "$REC/level-L$(printf %02d "$L").json" ]; do L=$((L + 1)); done
started=0; nrest=0; nhard=0; WHY=; held=; nostart=
say "supervisor started (pid $$) for the run $RUN: levels $FIRST to $LAST, first open level $L; limits: mine $HARD_GIB GiB, available $AVAIL_GIB GiB, disk $DISK_GIB GiB"
if alive_master; then started=$L; say "the master $(mpid) is running: adopted as level $L"; fi
while [ "$L" -le "$LAST" ]; do
  LL=$(printf %02d "$L")
  if [ -f "$C/QUIT" ]; then say "file QUIT: the supervisor ends and leaves the run as it is"; rm -f "$C/QUIT"; break; fi
  if alive_master; then
    guard_wait
    [ "$WHY" = quit ] && continue
  fi
  P=$(mpid)
  if [ -f "$REC/level-L$LL.json" ]; then
    [ "$started" = "$L" ] && cleanup_session "$P"
    after_level || break
    if [ ! -s "$REC/states-L$LL.jsonl" ]; then say "THE ENUMERATION HAS ENDED: level $L leaves no state"; date > "$C/ENDED"; break; fi
    rm -f "$C/RECONF"
    if [ "$WHY" = disk ]; then alarm "level $L was finished, but the disk is nearly full ($(disk_gib) GiB free); the supervisor ends"; break; fi
    if [ -f "$W/STOP" ] && [ "$WHY" != reconf ]; then say "level $L was finished and the file STOP is there; the supervisor ends (start it again to continue)"; break; fi
    L=$((L + 1)); nrest=0; nhard=0; WHY=
    continue
  fi
  if [ "$started" = "$L" ]; then      # a master of this level has gone without finishing it
    cleanup_session "$P"
    case "$WHY" in
      reconf) rm -f "$C/RECONF";;
      disk) alarm "level $L: the run was stopped because the disk is nearly full ($(disk_gib) GiB free); the supervisor ends"; break;;
      hard) nhard=$((nhard + 1))
            echo $(( $(cat "$C/memcut-L$LL" 2>/dev/null || echo 0) + MEMSTEP )) > "$C/memcut-L$LL"
            if [ "$nhard" -gt "$MAXHARD" ]; then alarm "level $L: the memory guard has acted $nhard times; the supervisor ends and nothing runs"; break; fi
            alarm "level $L: the memory guard has ended the master (event $nhard); the cap is lowered by $(cat "$C/memcut-L$LL") GB and the level starts again";;
      stall) nrest=$((nrest + 1))
            alarm "level $L: no solve was recorded for too long; the master was ended (event $nrest) and the level starts again";;
      *) if [ -f "$W/STOP" ]; then say "level $L: the run was stopped with the file STOP; the supervisor ends (start it again to continue)"; break; fi
         nrest=$((nrest + 1))
         alarm "level $L: the master $P has ended without finishing the level (event $nrest); last lines of its log follow in campaign.log"
         tail -n 6 "$W/run.log" | cut -c1-300 >> "$LOG";;
    esac
    if [ "$nrest" -gt "$MAXRESTART" ]; then alarm "level $L: $nrest unexpected ends; the supervisor ends and nothing runs"; break; fi
    WHY=
    sleep "$PAUSE"
  fi
  while [ -f "$C/HOLD" ] && [ ! -f "$C/QUIT" ]; do
    [ -z "$held" ] && say "level $L: file HOLD: nothing is started while it exists"; held=1; sleep "$POLL"
  done
  held=
  [ -f "$C/QUIT" ] && continue
  start_level "$L"; rc=$?
  if [ $rc -ne 0 ]; then      # no settings for the level, or too little memory free: say it once, try again every ten minutes
    [ "$nostart" = "$L" ] || alarm "level $L could not be started (settings in levels.conf missing, or too little memory free: see campaign.log); trying again every ten minutes"
    nostart=$L
    n=0; while [ $n -lt 600 ] && [ ! -f "$C/QUIT" ]; do sleep "$POLL"; n=$((n + POLL)); done
    continue
  fi
  started=$L; WHY=; nostart=
  sleep 10
done
[ "$L" -gt "$LAST" ] && say "level $LAST is done: the supervisor ends"
say "supervisor $$ has ended"
rm -f "$C/campaign.pid"
