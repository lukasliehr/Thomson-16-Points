#!/bin/bash
# Keep the wide integer evaluations in separate Lake invocations.
set -euo pipefail
cd "$(dirname "$0")"/../..
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
width=${1:-2}
[[ "$width" =~ ^[1-9][0-9]*$ ]] || exit 2
types=(011 012 022 111 112 122 222)
trees=()
for t in "${types[@]}"; do
    trees+=("Certificates.Separation.Degree3.T$t")
done
lake build N16.Separation.Degree7 N16.Separation.Net.Main
for ((i=0;i<${#trees[@]};i+=width)); do
    lake build "${trees[@]:i:width}"
done
for t in "${types[@]}"; do
    lake build "Certificates.Separation.Degree3.Link$t"
done
lake build N16.Separation.Degree3
