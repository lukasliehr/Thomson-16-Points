"""What did the solves of a level cost? (reads the record of the solves; floating point, nothing here is a certificate)

    python levelcost.py SOLVES THETA LEVEL [FROM [TO]]

SOLVES: rec/enum16/solves.jsonl.  Counts the solves whose tag begins with "L<LEVEL>:" at the contact threshold THETA and
whose date lies between FROM and TO (text as in the records, e.g. 2026-11-30T02:03; default: all).  The level file of a
run that was stopped and started again within a level counts only the solves of its last session; this table does not
have that limit, but it cannot tell two runs apart that worked on the same level at the same threshold in the same
hours: choose FROM and TO so that only one did.

Per kind of solve (tag), number of labelled points and degree: number, excluded, time in hours (wall time of the solve
times its threads: hours of a core that was occupied), median and largest wall time, largest resident memory.
"""
import collections
import json
import statistics
import sys

f, theta, lev = sys.argv[1], sys.argv[2], int(sys.argv[3])
t0 = sys.argv[4] if len(sys.argv) > 4 else ""
t1 = sys.argv[5] if len(sys.argv) > 5 else "9"
G = collections.defaultdict(list)
first, last = "9", ""
for l in open(f):
    try:
        r = json.loads(l)
    except Exception:                                       # a line that is being written
        continue
    if r.get("theta", "2/5") != theta or not r.get("tag", "").startswith(f"L{lev}:"):
        continue
    d = r.get("date", "")
    if not (t0 <= d <= t1):
        continue
    first, last = min(first, d), max(last, d)
    G[(r["tag"].split(":")[1], r["n"], r["D"], r.get("threads", 1))].append(r)
print(f"level {lev}, theta {theta}: solves dated {first} to {last}")
print("   kind      points  degree  threads   solves  excluded   core-hours   median s   largest s   largest GB")
tot = collections.Counter()
for (kind, n, D, th), R in sorted(G.items(), key=lambda x: (x[0][2], x[0][1], x[0][0], x[0][3])):
    w = [r["wall_s"] for r in R]
    h = sum(w) * th / 3600
    tot[("n", D)] += len(R)
    tot[("h", D)] += h
    print(f"   {kind:9s} {n:5d} {D:7d} {th:8d} {len(R):8d} {sum(1 for r in R if r['st'] == 'X'):9d} {h:12.2f} {statistics.median(w):10.0f} {max(w):11.0f} "
          f"{max(r.get('rss_mb', 0) for r in R) / 1024:11.1f}")
for D in sorted({k[1] for k in tot}):
    print(f"   degree {D}: {tot[('n', D)]} solves, {tot[('h', D)]:.1f} core-hours")
print(f"   in all: {sum(v for k, v in tot.items() if k[0] == 'n')} solves, {sum(v for k, v in tot.items() if k[0] == 'h'):.1f} core-hours")
