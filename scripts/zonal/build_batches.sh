#!/bin/bash
# Build the small kernel-only certificate modules. Lake maintains the cache.
set -euo pipefail
cd "$(dirname "$0")"/../..
export LEAN_NUM_THREADS=${1:-8}
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864:glibc.malloc.mmap_threshold=33554432
shopt -s nullglob
files=(Certificates/Zonal/Cases/B*.lean)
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
