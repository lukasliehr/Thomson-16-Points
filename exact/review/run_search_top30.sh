#!/bin/bash
# Reviewer's script: rv_search.py on the five onion cells of top30 (starts: the best known configuration in the labelling
# of the cell and perturbations of it), 2 at a time.
cd "$(dirname "$0")" || exit 2
ls ../../top30/cert/onion*.cert.json.gz | sed 's#.*/##; s#\.cert\.json\.gz$##' | xargs -P 2 -I{} sh -c \
 'python3 -B rv_search.py ../../top30/cert/{}.cert.json.gz --cfg ../../top30/cfg/{}.json --init out/star-labelled.json:box-star-d120-D6-c0030.cert.json.gz --starts 10 --spread 0.25 --seed 5 --out out/search-{}.json > out/search-{}.txt 2>&1; tail -1 out/search-{}.txt'
