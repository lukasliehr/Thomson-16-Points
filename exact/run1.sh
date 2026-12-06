#!/bin/bash
# usage: run1.sh NAME [extra options of symcert.py]   -- one invariant cell: certificate, then the exact check
cd ~/Extrapolation/N16/exact
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
P=~/N16/env/py/bin/python
n=$1; shift
/usr/bin/time -v nice -n 19 $P -B symcert.py ../cfg/$n.json certs/$n.cert.json.gz --save-red work/$n.red.npz "$@" > work/$n.mk.log 2>&1
/usr/bin/time -v nice -n 19 $P -B check16.py certs/$n.cert.json.gz --upper 92911655303/1000000000 --cfg ../cfg/$n.json --report reports/$n.report.json > work/$n.check.log 2>&1
echo done > work/$n.done
