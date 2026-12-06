#!/bin/bash
# Creates the certificates of certs/ from the configuration files (floating point: solver, repair, rounding) and records
# the time and the memory of every step in work/ (NAME.mk.log: creation, NAME.check.log: the exact check alone).
# Needs the interpreter of the server (numpy, scipy, clarabel).
#   ./make_all.sh          on worldstream; at most three processes of about 2 GB at a time, nice 19
# Afterwards: ./check_all.sh
cd "$(dirname "$0")" || exit 2
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
P=${PYTHON:-$HOME/N16/env/py/bin/python}
T="/usr/bin/time -v nice -n 19"
UP=92911655303/1000000000
mkdir -p certs work reports
: > work/make_all.done
# the exclusion cell: degree 4, two-point terms of degree 12
$T $P -B mkcert.py ../cfg/ext8-002.json certs/ext8-002.cert.json --over D=4 --over zonal=12 --over minor_deg=12 \
    --save work/ext8-002.sol.npz > work/ext8-002.mk.log 2>&1
$T $P -B check16.py certs/ext8-002.cert.json --upper $UP > work/ext8-002.check.log 2>&1
# the inner cells: reduced solve, sharp repair, expansion; then the same solver solution repaired without the sharp step
inner() {
    local n=$1
    $T $P -B symcert.py ../cfg/$n.json certs/$n.cert.json.gz --sharp --refine 6 --save-red work/$n.red.npz > work/$n.mk.log 2>&1
    $T $P -B symcert.py ../cfg/$n.json certs/$n.plain.cert.json.gz --refine 4 --load-red work/$n.red.npz > work/$n.plain.mk.log 2>&1
    $T $P -B check16.py certs/$n.cert.json.gz --upper $UP > work/$n.check.log 2>&1
    $T $P -B check16.py certs/$n.plain.cert.json.gz --upper $UP > work/$n.plain.check.log 2>&1
    $T $P -B check16.py certs/$n.cert.json.gz --upper $UP --pure > work/$n.check-pure.log 2>&1
    $T $P -B spot16.py certs/$n.cert.json.gz > work/$n.spot.log 2>&1
    echo finished > work/$n.done
}
for n in near-r-30-d120-b120-D6-c0030 box-star-d120-D6-c0030 box-star-d060-D6-c0150; do inner $n & done
wait
grep -h "^written" work/*.mk.log
echo finished > work/make_all.done
