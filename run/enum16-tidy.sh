#!/bin/bash
# Copies the side results and the logs of the enumeration (Section 7 of STRATEGY.md) from the work folder enum/ to
# rec/enum16/side/, logs/enum16/ and run/enum16-side/.  Idempotent; the work folder is left as it is.
cd ~/Extrapolation/N16 || exit 1
mkdir -p rec/enum16/side/pilot logs/enum16 run/enum16-side
cp -p enum/orc-*.jsonl enum/deg-*.jsonl enum/deg8-*.jsonl enum/smp-*.txt enum/all-*.txt enum/pats-*.txt enum/graphs-L0*.txt \
      enum/excl-sample.txt enum/orc-check.txt enum/samp16.json rec/enum16/side/ 2>/dev/null
cp -p enum/pilot/*.json rec/enum16/side/pilot/ 2>/dev/null
cp -p enum/*.log enum/pilot/*.log logs/enum16samp.log logs/enum16/ 2>/dev/null
for d in thinA thinMC20 B5 B6 C20 M MC20; do [ -f enum/$d/run.log ] && cp -p enum/$d/run.log logs/enum16/run-$d.log; done
cp -p enum/*.sh enum/*.py enum/pilot/*.sh enum/pilot/*.py run/enum16-side/ 2>/dev/null
echo "side: $(ls rec/enum16/side | wc -l) files; logs: $(ls logs/enum16 | wc -l); scripts: $(ls run/enum16-side | wc -l)"
du -sh rec/enum16 logs/enum16 run/enum16-side
