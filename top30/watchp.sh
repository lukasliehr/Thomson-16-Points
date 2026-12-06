#!/bin/bash
# usage (on the LOCAL machine): watchp.sh N [HOURS=5]
#
# Waits, over one ssh connection to worldstream, until N pilot cells without symmetry have a record in top30/rec
# (files *.json that are not *.sym.json and are not empty), or HOURS have passed; then prints their table, the log of
# the queue and the state of the enumeration.  It only reads.  For a session that wants to be called when pilots end.
N=${1:?number of records}; H=${2:-5}
ssh -o BatchMode=yes -o ServerAliveInterval=60 -o ServerAliveCountMax=5 worldstream bash -s -- "$N" "$H" <<'EOF'
N=$1; H=$2
cd ~/Extrapolation/N16/top30 || exit 1
cnt() { find rec -maxdepth 1 -name '*.json' ! -name '*.sym.json' ! -name 'samp30*' ! -name 'twil-*' -size +0 | wc -l; }
t0=$(date +%s); why=
while [ -z "$why" ]; do
  if [ "$(cnt)" -ge "$N" ]; then why="$(cnt) pilot records"
  elif [ -s ../enum/campaign-T30/ALARM ]; then why="the file ALARM of the enumeration exists"
  elif [ $(( $(date +%s) - t0 )) -gt $((H * 3600)) ]; then why="time limit of $H h"
  else sleep 60; fi
done
echo "WOKEN: $why"; date
~/N16/env/py/bin/python -B summ.py | grep -v "\.sym \|samp30\|twil-" | cut -c1-190
echo "--- queue:"; tail -n 8 logs/queue.log | cut -c1-200
echo "--- pilots running:"; ps -u "$(id -un)" -o pid,rss,etime,args | grep "[r]uncell" | grep -v "usr/bin/time" | cut -c1-130
echo "--- enumeration:"; cut -c1-300 ../enum/campaign-T30/status; cat ../enum/campaign-T30/ALARM 2>/dev/null
free -g | sed -n 2p
EOF
