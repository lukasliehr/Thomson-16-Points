#!/bin/bash
# Packs the large data of N = 16 for the handoff to GitHub (6 Dec 2026). Reads the data folders only; writes into ship/.
set -u -o pipefail
cd ~/Extrapolation/N16 || exit 1
S=ship
log() { echo "$(date "+%m-%d %H:%M:%S") $*" >> $S/make.log; }
log "start"
for d in top30/sol top30/cert sol/theta-3_10 cert/theta-3_10; do
  n=$(echo "$d" | tr / -)
  log "tar $d"
  LC_ALL=C nice -n 19 ionice -c2 -n7 tar --sort=name -cf - "$d" | split -b 1900M -d -a 3 - "$S/$n.tar." || { log "FAILED tar $d"; exit 1; }
  log "done $d: $(ls $S/$n.tar.* | wc -l) parts"
done
log "manifest of the files"
find top30/sol top30/cert sol/theta-3_10 cert/theta-3_10 -type f -print0 | LC_ALL=C sort -z | nice -n 19 ionice -c2 -n7 xargs -0 sha256sum > $S/data-files.sha256 || { log "FAILED manifest"; exit 1; }
log "sums of the parts"
(cd $S && nice -n 19 sha256sum *.tar.* > SHA256SUMS) || { log "FAILED sums"; exit 1; }
log "ALL DONE"
