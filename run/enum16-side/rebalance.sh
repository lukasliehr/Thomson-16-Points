#!/bin/bash
# usage: rebalance.sh DONOR RECEIVER THETA THREADS THIN [LASTLEVEL]
# When the forecast run thin<DONOR> has ended (its log says "finished"), the run thin<RECEIVER> is stopped gently and
# started again with THREADS processes (it continues where it was).  Used on 29 November to hand the cores of the runs
# that end first to the runs that are behind:   rebalance.sh P25 P20 1/5 16 7:1.0,8:0.085,9:0.5
# Corrected on 29 November, 18:40: the version of the afternoon started the receiver five seconds after the line
# "stopped" appeared in its log, while its master process was still ending; the launcher then refused ("already
# running") and the receiver stayed stopped for three hours.  Now the script waits until that process is gone, and
# writes what it does to enum/rebalance-<RECEIVER>.log.
don=$1; rec=$2; th=$3; t=$4; thin=$5; last=${6:-12}
cd ~/Extrapolation/N16
L=enum/rebalance-$rec.log
until grep -q " finished" enum/thin$don/run.log; do sleep 30; done
grep -q " finished" enum/thin$rec/run.log && { echo "$(date) receiver had finished" >> $L; exit 0; }
p=$(cat enum/thin$rec/run.pid)
touch enum/thin$rec/STOP
echo "$(date) asked thin$rec (pid $p) to stop" >> $L
while kill -0 "$p" 2>/dev/null; do sleep 5; done
grep -q " finished" enum/thin$rec/run.log && { echo "$(date) receiver finished meanwhile" >> $L; exit 0; }
echo "$(date) pid $p is gone; starting thin$rec with $t processes" >> $L
run/enum16-side/scan3.sh $rec $th $t $last $thin >> $L 2>&1
