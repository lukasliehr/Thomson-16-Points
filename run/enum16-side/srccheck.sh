#!/bin/bash
# usage: srccheck.sh [RUN=T30]        (on the server)
# The programs of src/ as they were when the hashes were recorded (1 December 2026, 09:58, while level 10 of the run
# T30 was going; none had changed since 30 November 06:12, before the run was started).  Every solve of the enumeration
# from level 10 on is a fresh process that imports these files from the disk, so a changed file would change what a
# solve means in the middle of the run (finding M1 of REVIEW-enum.md).  Prints "src unchanged" or the files that differ,
# and in that case writes the file enum/campaign-RUN/ALARM-SRC.  src/ and its *.py are kept read-only (chmod a-w); to
# change a program there on purpose: stop the enumeration first, chmod u+w, replace, record new hashes.
run=${1:-T30}
cd ~/Extrapolation/N16/src || exit 2
if sha256sum --quiet -c ../enum/campaign-$run/src.sha256 > /tmp/srccheck.$$ 2>&1; then echo "src unchanged ($(wc -l < ../enum/campaign-$run/src.sha256) files)"; rm -f /tmp/srccheck.$$; exit 0; fi
{ date; cat /tmp/srccheck.$$; } | tee ../enum/campaign-$run/ALARM-SRC
rm -f /tmp/srccheck.$$
exit 1
