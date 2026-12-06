#!/bin/bash
# usage: scan2.sh RUN THETA THREADS MAXLEVEL THIN [more arguments of enum16run.py]
# Thinned continuation of a complete two-degree run (degree 4, then degree 6 decides) above its level 7:
#   scan2.sh T20 1/5 7 9 7:1.0,8:0.07,9:0.6
# Work folder enum/thin<RUN>, level files rec/enum16/thin<RUN>.  Stop gently: touch enum/thin<RUN>/STOP.
run=$1; th=$2; t=$3; l=$4; thin=$5; shift 5
cd ~/Extrapolation/N16
run/enum16x.sh thin$run $t $l --theta $th --root-mindeg --D2 6 --base 7 --base-rec ../rec/enum16/$run --thin $thin --mincap 7 --postcap 8 --mem-gb 30 "$@"
