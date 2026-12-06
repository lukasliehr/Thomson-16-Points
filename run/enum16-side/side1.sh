#!/bin/bash
# side checks, at most 12 threads together: degree 6 and 8 on samples of the kept patterns of levels 6 and 7; least energies
cd ~/Extrapolation/N16/src
P=~/N16/env/py/bin/python
( $P -B enum16deg.py ../enum/pats-L06.txt ../enum/deg-L06.jsonl 6 12 2 80 1; $P -B enum16deg.py ../enum/pats-L07.txt ../enum/deg-L07.jsonl 6 12 2 80 1 ) > ../enum/side1-d6.log 2>&1 &
( $P -B enum16deg.py ../enum/pats-L06.txt ../enum/deg-L06.jsonl 8 12 6 80 1; $P -B enum16deg.py ../enum/pats-L07.txt ../enum/deg-L07.jsonl 8 12 6 80 1 ) > ../enum/side1-d8.log 2>&1 &
( rm -f ../enum/orc-L07.jsonl; nice -n 19 $P -B enum16orc.py --file ../enum/pats-L07-s300.txt --out ../enum/orc-L07.jsonl --procs 4 --starts 24 ) > ../enum/side1-orc.log 2>&1 &
wait
