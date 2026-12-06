#!/bin/bash
# usage: certtop.sh [GIB=112]        (on the server, in top30/; a minute for each cell that needs it)
# Brings the certificates of the cells of the top up to date:
#   a cell without symmetry whose solution was kept (sol/NAME.npz) and whose report is missing or was not made with
#   the checker's option --plain: runcert.sh NAME (certificate from the kept solution, then the check);
#   a cell with a symmetry whose certificate exists (cert/NAME.cert.json.gz) but whose report is old: the check again.
# One at a time.  topstatus.py shows the result.
lim=${1:-112}
cd ~/Extrapolation/N16/top30 || exit 1
P=~/N16/env/py/bin/python
fresh() { [ -s "cert/$1.report.json" ] && grep -q '"plain": true' "cert/$1.report.json" && grep -q '"target_proved": true' "cert/$1.report.json"; }
for f in sol/*.npz; do
  n=$(basename "$f" .npz); [ -f "cfg/$n.json" ] || continue
  fresh "$n" || bash runcert.sh "$n" "$lim"
done
for f in cert/*.cert.json.gz; do
  n=$(basename "$f" .cert.json.gz); [ -f "cfg/$n.json" ] || continue
  fresh "$n" && continue
  (cd ../exact && nice -n 19 $P -B check16.py ../top30/cert/$n.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 --plain \
      --cfg ../top30/cfg/$n.json --report ../top30/cert/$n.report.json > ../top30/logs/$n.check.log 2>&1)
  st=$?  # read here: inside "$(date ...) ... $?" the status is that of date, always 0 (so logged until 1 Dec 2026, 13:30)
  echo "$(date '+%m-%d %H:%M:%S') cert: $n: checked again, exit status $st" >> logs/queue.log
done
