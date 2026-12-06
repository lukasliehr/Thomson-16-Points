#!/bin/bash
# usage: requeue.sh          (on the server; takes up to five minutes)
# Stops the queue of the top gently (cells that run go on), brings the certificates up to date (certtop.sh), makes the
# list of the cells that still have to be solved (mklist.py: cover/candidate.txt, try/acells.txt, cover/extra.txt) and
# starts the queue again with the settings of 1 December (see HANDOVER.md for what they mean).  Use it after any change
# of a cover, after a split, or when the queue has ended.
cd ~/Extrapolation/N16/top30 || exit 1
touch QSTOP
for i in $(seq 1 70); do [ "$(ps -u "$(id -un)" -o args= | grep -c "^bash queue.sh")" = 0 ] && break; sleep 5; done
[ "$(ps -u "$(id -un)" -o args= | grep -c "^bash queue.sh")" = 0 ] || { echo "the queue did not end; nothing changed"; exit 1; }
rm -f QSTOP
bash certtop.sh 112
(cd ../src && PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 nice -n 19 ~/N16/env/py/bin/python -B ../top30/mklist.py > ../top30/try/list.txt) || exit 1
[ -s try/list.txt ] && [ "$(wc -w < try/list.txt)" -gt 0 ] || { echo "nothing left to solve"; exit 0; }
# the settings can be changed from the environment; after the enumeration has ended (no master):
#   RESERVED_GB=0 BUDGET_GIB=100 MAXPAR=8 bash requeue.sh        (seven cells without symmetry at a time)
SYM_GB=${SYM_GB:-7} SYM_START_GB=${SYM_START_GB:-8} LIMIT_GIB=${LIMIT_GIB:-115} BUDGET_GIB=${BUDGET_GIB:-56} START_GIB=${START_GIB:-108} \
KILL_GIB=${KILL_GIB:-110} THREADS=${THREADS:-4} THREADS_SYM=${THREADS_SYM:-2} RESERVED_GB=${RESERVED_GB:-} \
  setsid nohup bash queue.sh ${MAXPAR:-6} $(cat try/list.txt) > /dev/null 2>&1 < /dev/null &
sleep 3; tail -n 1 logs/queue.log | cut -c1-200
