#!/bin/bash
# usage (on the LOCAL machine): watch.sh LEVEL [HOURS=5] [RUN=T30]
#
# Waits, over one ssh connection to worldstream, until the campaign (campaign.sh) has finished LEVEL (and four minutes
# more, so that the start of the next level shows), or the file ALARM has grown, or the supervisor has gone, or a
# level has left no state, or HOURS have passed; then prints where things stand.  For a session that wants to be
# called at such a moment: run it in the background.  It only reads; it changes nothing on the server.
L=${1:?level}; H=${2:-5}; RUN=${3:-T30}
ssh -o BatchMode=yes -o ServerAliveInterval=60 -o ServerAliveCountMax=5 worldstream bash -s -- "$L" "$H" "$RUN" <<'EOF'
L=$1; H=$2; RUN=$3
LL=$(printf %02d "$L"); MAX=$((H * 3600))
cd ~/Extrapolation/N16 || exit 1
C=enum/campaign-$RUN; t0=$(date +%s); a0=$(stat -c %s $C/ALARM 2>/dev/null || echo 0); why=
while [ -z "$why" ]; do
  a=$(stat -c %s $C/ALARM 2>/dev/null || echo 0)
  p=$(cat $C/campaign.pid 2>/dev/null)
  if [ "$a" -gt "$a0" ]; then why="the file ALARM has grown"
  elif [ -f $C/ENDED ]; then why="a level has left no state (file ENDED)"
  elif [ -z "$p" ] || ! kill -0 "$p" 2>/dev/null; then why="the supervisor is not running"
  elif [ -f rec/enum16/$RUN/level-L$LL.json ]; then why="level $L is done"; sleep 240
  elif [ $(( $(date +%s) - t0 )) -gt $MAX ]; then why="time limit of $H h"
  else sleep 60; fi
done
echo "WOKEN: $why"; date
cut -c1-400 $C/status
tail -n 14 $C/campaign.log | cut -c1-420
if [ -s $C/ALARM ]; then echo "--- ALARM:"; cat $C/ALARM; fi
echo "--- levels done:"; grep "done:" enum/$RUN/run.log | tail -n 4 | cut -c1-330
free -g | sed -n 2p; uptime
EOF
