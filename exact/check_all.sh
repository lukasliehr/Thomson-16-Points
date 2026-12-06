#!/bin/bash
# Runs the exact checker on every certificate of certs/ with its target and writes reports/.
#   ./check_all.sh            PYTHON=/path/to/python chooses the interpreter (default python3); PURE=1 forbids gmpy2
# The script uses nothing of an earlier run: the log and every report are emptied before the check that writes them, and
# the exit status of every check is tested.  Exit status 0 and the line "RESULT: ALL TARGETS PROVED" mean that every
# certificate was read and that its bound exceeds its target.
# Targets (E~ = 92911655303/10^9, the upper bound for the least energy of statement (U) of STRATEGY.md):
#   exclusion cell           B > E~
#   inner cells (4.1)        B > E~ - 4.3e-5,  E~ - 1.08e-5,  E~ - 1.2e-6
cd "$(dirname "$0")" || exit 2
PY=${PYTHON:-python3}
OPT=""
[ -n "$PURE" ] && OPT="--pure"
UP=92911655303/1000000000
mkdir -p reports
: > reports/check_all.log
fail=0
run() {    # run FILE CONFIG TARGET
    local f=$1 cfg=$2 tg=$3
    local base=${f%.gz}; base=${base%.cert.json}
    local rep=reports/$base.report.json
    : > "$rep"
    if [ ! -s "certs/$f" ]; then echo "MISSING certs/$f" | tee -a reports/check_all.log; fail=1; return; fi
    $PY -B check16.py "certs/$f" --upper $UP --target "$tg" --cfg "../cfg/$cfg.json" --report "$rep" $OPT >> reports/check_all.log 2>&1
    local st=$?
    if [ $st -ne 0 ] || [ ! -s "$rep" ]; then fail=1; fi
    echo "$base: exit status $st; $(grep -E 'CERTIFIED' reports/check_all.log | tail -n 1); $(grep -E '^ *target' reports/check_all.log | tail -n 1 | sed 's/^ *//')"
}
run ext8-002.cert.json ext8-002 92911655303/1000000000
for v in "" ".plain"; do
    run near-r-30-d120-b120-D6-c0030$v.cert.json.gz near-r-30-d120-b120-D6-c0030 92911612303/1000000000
    run box-star-d120-D6-c0030$v.cert.json.gz box-star-d120-D6-c0030 92911644503/1000000000
    run box-star-d060-D6-c0150$v.cert.json.gz box-star-d060-D6-c0150 92911654103/1000000000
done
if [ $fail -eq 0 ]; then echo "RESULT: ALL TARGETS PROVED" | tee -a reports/check_all.log; else echo "RESULT: FAILED" | tee -a reports/check_all.log; fi
exit $fail
