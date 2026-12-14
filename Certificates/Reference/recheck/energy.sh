#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=$(cd "$(dirname "$0")" && pwd)
g++ -std=c++20 -O3 -march=native -Wall -fsanitize=undefined -fno-sanitize-recover=all "$base/energy.cpp" -o "$tmp/energy"
python3 -B "$base/energy.py" | "$tmp/energy"
