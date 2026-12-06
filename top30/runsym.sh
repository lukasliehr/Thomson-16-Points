#!/bin/bash
# usage: runsym.sh NAME                      (on the server; NAME: a file top30/cfg/NAME.json; THREADS in the environment)
# Solves the invariant cell NAME (every point a class of its own, mapped to itself by a group of relabellings) by the
# reduced program, as tbsym.py does, and writes its exact certificate in the same run: top30/symcert2.py (the solver's
# solution expanded over the group, no repair, rounded), then the exact check against E~ = 92911655303/10^9
# (exact/check16.py; exit status 0 only if the certified bound exceeds E~).
#   top30/rec/NAME.sym.json                         record of the solve, in the format of tbsym.py (floating point)
#   top30/cert/NAME.cert.json.gz, ....mk.json       the certificate and the record of its creation
#   top30/cert/NAME.report.json, logs/NAME.check.log  what the checker found (the bound as a fraction)
#   top30/logs/NAME.err                             time and memory
# Until 1 December 2026, 08:45, this script called tbsym.py (no certificate): that version is runsym_tb.sh.
# queue.sh counts a process "symcert2.py ../top30/cfg/..." as a cell of top30 (14 GB); a queue started before that was
# added to it does not see such a process.  What the checker prints is the result; the rest is floating point.
name=${1:?NAME}
cd ~/Extrapolation/N16/src || exit 1
P=~/N16/env/py/bin/python; T=../top30
export OPENBLAS_NUM_THREADS=${THREADS:-1} OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=${THREADS:-1} PYTHONDONTWRITEBYTECODE=1    # OPENBLAS: the pivoted QR of the reduction; the solver has its own threads
mkdir -p $T/cert
rm -f $T/cert/$name.cert.json.gz $T/cert/$name.report.json
/usr/bin/time -v nice -n 19 $P -B $T/symcert2.py $T/cfg/$name.json $T/cert/$name.cert.json.gz --refine 0 --threads ${THREADS:-1} > $T/rec/$name.sym.json 2> $T/logs/$name.err
[ -s $T/cert/$name.cert.json.gz ] || { echo "$(date '+%m-%d %H:%M:%S') cert: $name: no certificate was written" >> $T/logs/queue.log; exit 1; }
nice -n 19 $P -B ../exact/check16.py $T/cert/$name.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 --plain \
     --cfg $T/cfg/$name.json --report $T/cert/$name.report.json > $T/logs/$name.check.log 2>&1
st=$?    # read here: inside "$(date ...) ... $?" the status is that of date, always 0 (so logged until 1 Dec 2026, 13:30)
echo "$(date '+%m-%d %H:%M:%S') cert: $name: checker exit status $st (0: the certified bound exceeds E~)" >> $T/logs/queue.log
