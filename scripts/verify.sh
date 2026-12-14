#!/bin/bash
# Replay the exact Lean sources. Every build stage uses Lake's normal cache.
set -euo pipefail
cd "$(dirname "$0")"/..
mode=${1:-showcase}
case "$mode" in
  candidate|showcase|all) ;;
  *) echo "usage: scripts/verify.sh [candidate|showcase|all]" >&2; exit 2 ;;
esac
export GLIBC_TUNABLES=${GLIBC_TUNABLES:-glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864:glibc.malloc.mmap_threshold=33554432}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export PYTHONDONTWRITEBYTECODE=1
# The final module imports tens of thousands of short proofs.
hard=$(ulimit -Hn)
if [[ "$hard" == unlimited || "$hard" -ge 262144 ]]; then
    ulimit -Sn 262144
elif [[ "$hard" -gt $(ulimit -Sn) ]]; then
    ulimit -Sn "$hard"
fi
if [[ $mode == candidate ]]; then
    python3 Certificates/unpack.py --candidate
    lake build N16.Candidate.Showcase
    exit 0
fi
python3 Certificates/unpack.py
# The large three-point witnesses need the most memory per process.
lake build Certificates.Inner.Sharp
lake build N16.Candidate.Showcase Certificates.Cones.Degree
bash scripts/separation/stars.sh "${STAR_THREADS:-$LEAN_NUM_THREADS}"
lake build Certificates.Estimates.Counts N16.Crossing.NoFour
bash scripts/zonal/build_batches.sh "${ZONAL_THREADS:-$LEAN_NUM_THREADS}"
lake build Certificates.Zonal.All Certificates.Localization
bash scripts/typed/build_patches.sh "${PATCH_THREADS:-$LEAN_NUM_THREADS}"
lake build Certificates.Fan.Conclusion
# Use more processes for the smaller graph continuation modules if desired.
python3 scripts/fan/replay.py --jobs "${FAN_THREADS:-$LEAN_NUM_THREADS}"
if [[ $mode == all ]]; then
    lake build
else
    lake build Showcase_WithProofs
fi
