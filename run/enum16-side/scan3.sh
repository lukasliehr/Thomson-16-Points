#!/bin/bash
# usage: scan3.sh RUN THETA THREADS MAXLEVEL THIN [more arguments of enum16run.py]
# Thinned continuation of a FORECAST run (degree 4 with the margins M below, which imitate the family of degree 6;
# see the head of src/enum16run.py) above its complete level 7:
#   scan3.sh P20 1/5 6 12 7:1.0,8:0.1,9:0.5
# Work folder enum/thin<RUN>, level files rec/enum16/thin<RUN>.  Stop gently: touch enum/thin<RUN>/STOP.
# A forecast of the sizes of the families; its "excluded" patterns are not excluded by any bound that was computed.
M=${MARGINS:-5:-0.015,8:-0.025,9:-0.03}
run=$1; th=$2; t=$3; l=$4; thin=$5; shift 5
cd ~/Extrapolation/N16
run/enum16x.sh thin$run $t $l --theta $th --root-mindeg --margins $M --base 7 --base-rec ../rec/enum16/$run --thin $thin --mincap 7 --postcap 8 --mem-gb 60 "$@"
