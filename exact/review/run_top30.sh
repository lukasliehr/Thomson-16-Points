#!/bin/bash
# Reviewer's script: runs check16.py on the six top30 certificates (pure Python), 3 at a time, outputs in review/out/base.
cd "$(dirname "$0")/.." || exit 2
mkdir -p review/out/base
ls ../top30/cert/*.cert.json.gz | sed 's#.*/##; s#\.cert\.json\.gz$##' | xargs -P 3 -I{} sh -c \
 'python3 -B check16.py ../top30/cert/{}.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 --cfg ../top30/cfg/{}.json --report review/out/base/{}.report.json > review/out/base/{}.log 2>&1; echo "{} exit $?"'
