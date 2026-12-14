#!/bin/bash
# Keep the number of large certificate modules eligible at once small.
set -euo pipefail
cd "$(dirname "$0")"/../..
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
width=${1:-2}
[[ "$width" =~ ^[1-9][0-9]*$ ]] || exit 2
lake build N16.Separation.Initial
lake build N16.Separation.Stationary
bands=()
for f in LeanCode/N16/Separation/Band*.lean; do
    tag=${f##*/}
    bands+=("N16.Separation.${tag%.lean}")
done
for ((i=0;i<${#bands[@]};i+=width)); do
    lake build "${bands[@]:i:width}"
done
lake build N16.Separation.Gap
