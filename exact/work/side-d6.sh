#!/bin/bash
# side measurement: the exclusion cell ext8-002 at degree 6 (free points, two-point degree 12)
cd ~/Extrapolation/N16/exact
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
P=~/N16/env/py/bin/python
/usr/bin/time -v nice -n 19 $P -B mkcert.py ../cfg/ext8-002.json work/ext8-002.D6.cert.json.gz --over D=6 --over zonal=12 --over minor_deg=12 > work/ext8-002.D6.mk.log 2>&1
/usr/bin/time -v nice -n 19 $P -B check16.py work/ext8-002.D6.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 > work/ext8-002.D6.check.log 2>&1
echo finished > work/ext8-002.D6.done
