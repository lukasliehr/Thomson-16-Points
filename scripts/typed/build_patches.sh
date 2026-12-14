#!/bin/bash
# Compile the explicitly available induced-patch modules in groups.
set -euo pipefail
cd "$(dirname "$0")"/../..
export LEAN_NUM_THREADS=${1:-3}
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864:glibc.malloc.mmap_threshold=33554432
shopt -s nullglob
files=(Certificates/Patches/Proofs/{Patch,Later,Tail}*.lean)
[[ ${#files[@]} -gt 0 ]] || exit 1
step=1024
lo=${2:-0}
hi=${3:-${#files[@]}}
for ((a=lo;a<hi;a+=step));do
    targets=()
    for ((i=a;i<a+step&&i<hi;i++)); do
        file=${files[i]}
        mod=${file%.lean}
        targets+=("${mod//\//.}")
    done
    echo "Starting at $a of $hi, elapsed ${SECONDS}s"
    lake build "${targets[@]}"
done
echo "Batch build complete, elapsed ${SECONDS}s"
