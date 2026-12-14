#!/bin/bash
# Complete verification, including the refined energy enclosure.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"/..
sha256sum --quiet -c smaller/SHA256SUMS
bash smaller/check.sh "${1:-4}"
python3 smaller/identify.py
echo 'PASS  N16 proof checks and refined energy enclosure'
