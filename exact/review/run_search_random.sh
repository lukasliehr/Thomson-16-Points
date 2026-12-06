#!/bin/bash
# Reviewer's script: rv_search.py on the six top30 cells from RANDOM starts (with a feasibility phase), 2 at a time.
cd "$(dirname "$0")" || exit 2
ls ../../top30/cert/*.cert.json.gz | sed 's#.*/##; s#\.cert\.json\.gz$##' | xargs -P 2 -I{} sh -c \
 'python3 -B rv_search.py ../../top30/cert/{}.cert.json.gz --cfg ../../top30/cfg/{}.json --starts 8 --seed 9 --feas --out out/search-random-{}.json > out/search-random-{}.txt 2>&1; tail -1 out/search-random-{}.txt'
