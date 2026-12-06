"""Kept patterns (degree 4) solved again with other degrees, against the least energy found in their cells."""
import sys, json, collections
enumdir = sys.argv[1]
orc = {}
import glob
for f in glob.glob(enumdir + "/orc-L*.jsonl"):
    for l in open(f):
        r = json.loads(l); orc[r["key"]] = r["oracle"]
for k in sys.argv[2:]:
    rows = collections.defaultdict(dict)
    try:
        for l in open(f"{enumdir}/deg-L{int(k):02d}.jsonl"):
            r = json.loads(l); rows[r["key"]][r["D"]] = r
    except Exception:
        continue
    for D in (6, 8):
        v = [r[D] for r in rows.values() if D in r]
        if not v: continue
        nx = sum(1 for r in v if r["st"] == "X")
        t = sorted(r["solve_s"] + r["build_s"] for r in v)
        lowx = sum(1 for r in v if r["st"] == "X" and orc.get(r["key"]) is not None and orc[r["key"]] <= 0.17)
        print(f"level {k}, degree {D}: {len(v)} kept patterns solved, excluded {nx} ({100*nx/len(v):.0f} %), of which with a configuration within 0.17 found: {lowx}; "
              f"median time {t[len(t)//2]:.0f} s, largest memory {max(r['rss_mb'] for r in v)/1024:.1f} GB")
    both = [(r[6], r[8]) for r in rows.values() if 6 in r and 8 in r]
    if both:
        print(f"   both degrees on {len(both)} patterns: excluded by 6 and 8: {sum(1 for a, b in both if a['st']=='X' and b['st']=='X')}, by 8 only: {sum(1 for a, b in both if a['st']=='A' and b['st']=='X')}, by 6 only: {sum(1 for a, b in both if a['st']=='X' and b['st']=='A')}, by neither: {sum(1 for a, b in both if a['st']=='A' and b['st']=='A')}")
