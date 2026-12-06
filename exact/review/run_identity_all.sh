#!/bin/bash
# Reviewer's script: rv_identity.py on all real certificates (full: all triple types, 8 nodes), 3 at a time.
cd "$(dirname "$0")" || exit 2
{ ls ../../top30/cert/*.cert.json.gz; ls ../certs/*.cert.json.gz; } | xargs -P 3 -I{} sh -c \
 'b=$(basename {} .cert.json.gz); python3 -B rv_identity.py {} --configs 3 --points 3 --nodes 8 > out/identity-$b.txt 2>&1; echo "$b exit $?"'
