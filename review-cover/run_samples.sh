#!/bin/bash
# the reviewer's sampling runs: at most 3 processes at a time
cd "$(dirname "$0")"
python3 sample_cover.py candidate 101 1600000 > out/sample-candidate-101.txt 2>&1 &
python3 sample_cover.py candidate 102 1600000 > out/sample-candidate-102.txt 2>&1 &
( for g in g001 g002 g003 g004 g005 g006 g007 g008 g009 g010 g011 g012 g013 g014 g015 g016 g017 g018 g019 g020 g021 g022 g023 g024; do
    python3 sample_cover.py graph $g 7 200000
  done > out/sample-graphs.txt 2>&1
  python3 sample_cover.py candidate 103 1600000 > out/sample-candidate-103.txt 2>&1 ) &
wait
echo done
