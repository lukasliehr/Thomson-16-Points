#!/bin/bash
# usage: runcert.sh NAME [GIB=97] [UNTIL]   (on the server, detached; NAME: an excluded cell of top30 without symmetry
#                                         whose solver solution was kept in top30/sol/NAME.npz by runcell.py)
#
# Makes an exact certificate of the cell from the kept solution, without solving again and without the repair
# (exact/mkcert.py --sol ... --refine 0; the repair of exact/refine.py builds dense matrices, about 60 GB at 51,000
# equations), and checks it in exact rational arithmetic against E~ = 92911655303/10^9 (exact/check16.py with
# --target E~: exit status 0 only if the certified bound exceeds E~).  Nothing under exact/ is changed.
#   top30/cert/NAME.cert.json.gz, ....mk.json     the certificate and the record of its creation
#   top30/cert/NAME.report.json                   the checker's report (the bound as a fraction)
#   top30/logs/NAME.mkcert.log, NAME.check.log    what the two programs printed
# Memory and time, measured on the first cell (51,000 equations, 1 December): creation 61 s and 0.7 GB, check 2.2 s
# and 90 MB.  Each of the two processes is ended if the processes of the account together hold GIB or more (lines
# "cert: ..." in logs/queue.log), below the 104 GiB at which the cells of window.sh are ended and the 114 GiB at
# which the supervisor ends the enumeration; it is not started unless 2 GB are free below GIB.  What the checker
# prints is the result; everything else is floating point.
n=${1:?NAME}; lim=${2:-97}
cd ~/Extrapolation/N16/exact || exit 1
T=../top30
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
P=~/N16/env/py/bin/python
say() { echo "$(date '+%m-%d %H:%M:%S') cert: $*" >> $T/logs/queue.log; }
mine() { ps -u "$(id -un)" -o rss= | awk '{s += $1} END {printf "%d", s / 1048576 + 0.999}'; }
guarded() {     # guarded LOG COMMAND...: runs the command at nice 19, ends it at the limit; its exit status
  local log=$1; shift
  nice -n 19 "$@" > "$log" 2>&1 &
  local pid=$! g peak=0 r
  while kill -0 $pid 2>/dev/null; do
    g=$(mine)
    r=$(ps -o rss= -p $pid 2>/dev/null | tr -d ' '); [ -n "$r" ] && [ "$r" -gt "$peak" ] && peak=$r
    if [ "$g" -ge "$lim" ]; then kill $pid; say "$n: $g GiB in all: ended the process $pid ($2 $3)"; wait $pid; return 99; fi
    sleep 3
  done
  wait $pid; local st=$?
  say "$n: $(basename "$3") ended with status $st; its largest resident size seen: $((peak / 1024)) MB"
  return $st
}
[ -s $T/sol/$n.npz ] || { say "$n: no kept solution"; exit 1; }
# room: the account plus 2 GB must stay within the limit; with a third argument UNTIL (HHMM) the script waits for that
while [ $(( $(mine) + 2 )) -gt "$lim" ]; do
  if [ -z "$3" ] || [ $((10#$(date +%H%M))) -ge $((10#$3)) ]; then say "$n not started: $(mine) GiB in all"; exit 1; fi
  sleep 30
done
mkdir -p $T/cert
say "$n: making the certificate (limit $lim GiB)"
guarded $T/logs/$n.mkcert.log $P -B mkcert.py $T/cfg/$n.json $T/cert/$n.cert.json.gz --sol $T/sol/$n.npz --refine 0 || exit 1
: > $T/cert/$n.report.json
guarded $T/logs/$n.check.log $P -B check16.py $T/cert/$n.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 --plain \
        --cfg $T/cfg/$n.json --report $T/cert/$n.report.json
say "$n: checker exit status $? (0: the certified bound exceeds E~)"
