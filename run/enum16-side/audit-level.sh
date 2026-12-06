#!/bin/bash
# usage (on the LOCAL machine, in N16/):  bash run/enum16-side/audit-level.sh L          (L: a level that has ended)
#
# The independent check of a finished level of the enumeration, with the reviewer's programs of review-enum/ (standard
# library; findings M2 and L3 of REVIEW-enum.md).  It copies the level files, the record of all solves and the logs
# from the server into review-enum/data/ and runs
#   t1_closure.py   every chain step from every kept state of level L-1 and L ends in a kept state, in a pattern that
#                   contains a recorded exclusion, or in a closing that the rule of the first point forbids
#   t2_chains.py    every state on the chains of X*, of the second minimum and of 332 other configurations up to level
#                   L is kept or excluded, and no configuration lies in an excluded cell below the recorded bound
# and the check of the pinned programs on the server.  Expected: no line with HOLE or FALSE-EXCLUSION, "src unchanged".
# Outputs: review-enum/data/audit-L<L>.t1.out, .t2.out.  Takes minutes; grows with the level.
L=${1:?level}; P=$((L - 1))
cd "$(dirname "$0")/../../review-enum" || exit 1
mkdir -p data/T30
rsync -a worldstream:Extrapolation/N16/rec/enum16/T30/ data/T30/ || exit 1
rsync -a --append-verify worldstream:Extrapolation/N16/rec/enum16/solves.jsonl data/solves.jsonl || exit 1
rsync -a worldstream:Extrapolation/N16/enum/T30/run.log worldstream:Extrapolation/N16/enum/campaign-T30/campaign.log worldstream:Extrapolation/N16/enum/campaign-T30/levels.conf data/
[ -s "data/T30/states-L$(printf %02d "$L").jsonl" ] || { echo "level $L has no states file yet"; exit 1; }
python3 t1_closure.py data T30 3/10 "$L" "$P" "$L" > "data/audit-L$L.t1.out" 2>&1; s1=$?
python3 t2_chains.py data T30 3/10 "$L" data/configs.json > "data/audit-L$L.t2.out" 2>&1; s2=$?
echo "t1_closure: exit $s1; $(grep "^HOLES:" "data/audit-L$L.t1.out"); last lines:"; tail -n 4 "data/audit-L$L.t1.out" | cut -c1-200
echo "t2_chains: exit $s2; $(grep "^PROBLEMS:" "data/audit-L$L.t2.out"); $(grep -c "FALSE-EXCLUSION" "data/audit-L$L.t2.out") lines with FALSE-EXCLUSION; last lines:"; tail -n 4 "data/audit-L$L.t2.out" | cut -c1-200
ssh -o BatchMode=yes worldstream 'bash ~/Extrapolation/N16/run/enum16-side/srccheck.sh T30; grep -h "theta\|root-mindeg" ~/Extrapolation/N16/enum/campaign-T30/levels.conf | grep COMMON | cut -c1-200'
