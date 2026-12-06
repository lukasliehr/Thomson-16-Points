#!/bin/bash
# usage (on the LOCAL machine): watchc.sh N [HOURS=4]
#
# Waits, over one ssh connection to worldstream, until N more cells of top30 have a record (files rec/*.json, with or
# without symmetry, that are not empty and are newer than the start of this wait), or the file ALARM of the
# enumeration exists, or HOURS have passed; then prints the new records, the log of the queue, the cells that run
# and the state of the enumeration.  It only reads (and writes one marker file top30/logs/.watchc-<time>).
N=${1:?number of new records}; H=${2:-4}
ssh -o BatchMode=yes -o ServerAliveInterval=60 -o ServerAliveCountMax=5 worldstream bash -s -- "$N" "$H" <<'EOF'
N=$1; H=$2
cd ~/Extrapolation/N16/top30 || exit 1
mark=logs/.watchc-$(date +%m%d-%H%M%S); touch "$mark"
new() { find rec -maxdepth 1 -name '*.json' ! -name 'samp30*' ! -name 'twil-*' -size +0 -newer "$mark"; }
t0=$(date +%s); why=
while [ -z "$why" ]; do
  if [ "$(new | wc -l)" -ge "$N" ]; then why="$(new | wc -l) new records"
  elif [ -s ../enum/campaign-T30/ALARM-SRC ]; then why="a program of src/ has changed (ALARM-SRC)"
  elif [ -s ../cert/FAILED.txt ] && [ ../cert/FAILED.txt -nt "$mark" ]; then why="a solve of the enumeration was not certified (cert/FAILED.txt)"
  elif [ -s ../enum/campaign-T30/ALARM ]; then why="the file ALARM of the enumeration exists"
  elif [ $(( $(date +%s) - t0 )) -gt $((H * 3600)) ]; then why="time limit of $H h"
  else sleep 60; fi
done
echo "WOKEN: $why"; date
for f in $(new | sort); do n=$(basename "$f" .json); ~/N16/env/py/bin/python -B summ.py rec "$n" | grep "^$n " | cut -c1-200; done
echo "--- queue:"; tail -n 8 logs/queue.log | cut -c1-200
echo "--- cells running:"; ps -u "$(id -un)" -o pid,rss,nlwp,etime,args | grep "[r]uncell\|[t]bsym" | grep -v "usr/bin/time" | cut -c1-140
echo "--- enumeration:"; cut -c1-300 ../enum/campaign-T30/status; tail -n 3 ../enum/campaign-T30/campaign.log | cut -c1-260; cat ../enum/campaign-T30/ALARM 2>/dev/null
free -g | sed -n 2p
rm -f "$mark"
EOF
