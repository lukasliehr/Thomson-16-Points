#!/bin/bash
# usage (on the server, from the repository root ~/Extrapolation/N16):   bash setup/restore-data.sh [KEEP]
#
# Brings back the large data of the snapshot of 5 December 2026, 11:03 CET, which is not in git: the GitHub release
# n16-data-2026-12-05 of this repository holds it as 26 parts of plain tar (44 GiB):
#     top30-sol.tar.000              top30/sol/          61 files   the kept solutions of cells of the top
#     top30-cert.tar.000             top30/cert/        471 files   the certificates and reports of cells of the top
#     sol-theta-3_10.tar.000-008     sol/theta-3_10/ 29,271 files   the kept solutions of the enumeration's exclusions
#     cert-theta-3_10.tar.000-014    cert/theta-3_10/ 57,262 files  the certificates and reports of those exclusions
# It downloads the parts (again where one is missing), checks each against data/SHA256SUMS, unpacks them here and
# checks every one of the 87,065 files against data/data-files.sha256. The parts are deleted at the end unless the
# argument KEEP is given. Needs `gh` logged in with an account that may read this repository, and about 100 GB free.
set -euo pipefail
cd "$(dirname "$0")/.."
REPO=lukasliehr/Thomson-16-Points; TAG=n16-data-2026-12-05; D=.data-download
for d in top30/sol top30/cert sol/theta-3_10 cert/theta-3_10; do
  if [ -d "$d" ] && [ -n "$(ls -A "$d")" ]; then echo "$d exists and is not empty: nothing done (move it away first)"; exit 1; fi
done
mkdir -p "$D"
gh release download "$TAG" --repo "$REPO" --dir "$D" --pattern '*.tar.*' --skip-existing
cmp -s <(cut -c67- data/SHA256SUMS | sort) <(cd "$D" && ls *.tar.* | sort) || { echo "the parts in $D are not the 26 of data/SHA256SUMS"; exit 1; }
(cd "$D" && sha256sum -c ../data/SHA256SUMS) || { echo "a part is damaged: delete it from $D and run this again"; exit 1; }
for n in top30-sol top30-cert sol-theta-3_10 cert-theta-3_10; do
  echo "unpacking $n"
  cat "$D/$n".tar.* | tar -xf -
done
echo "checking every file against data/data-files.sha256 (some minutes)"
sha256sum --quiet -c data/data-files.sha256
echo "all $(wc -l < data/data-files.sha256) files are intact"
[ "${1:-}" = KEEP ] || rm -rf "$D"
