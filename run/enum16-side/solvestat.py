"""The solves on record by degree, number of labelled points and threads: how long, how much memory, how large the kept
solutions (reads the record of the solves; floating point, nothing here is a certificate).

    python solvestat.py SOLVES THETA [FROM [TO]]

SOLVES: rec/enum16/solves.jsonl.  FROM, TO: dates as in the records (2026-11-30T22:00).  Used to set the memory table
and the caps of a run (the column "largest GB" is what a cap has to reckon with) and to see how the size of the kept
solutions grows.
"""
import collections
import json
import statistics
import sys

f, theta = sys.argv[1], sys.argv[2]
t0 = sys.argv[3] if len(sys.argv) > 3 else ""
t1 = sys.argv[4] if len(sys.argv) > 4 else "9"
G = collections.defaultdict(list)
for line in open(f):
    try:
        r = json.loads(line)
    except Exception:                                       # a line that is being written
        continue
    if r.get("theta", "2/5") != theta or not (t0 <= r.get("date", "") <= t1):
        continue
    G[(r["D"], r["n"], r.get("threads", 1))].append(r)
print("degree points threads  solves  excluded  median s  largest s  median GB  90% GB  largest GB  solution MB (median, largest)  errors  early stops")
for k in sorted(G):
    R = G[k]
    w = [r["wall_s"] for r in R]
    rs = sorted(r.get("rss_mb", 0) / 1024 for r in R)
    sb = [r["sol_bytes"] / 1e6 for r in R if "sol_bytes" in r]
    errs = sum(1 for r in R if r.get("note") == "err")
    num = sum(1 for r in R if r.get("note") == "num")
    nx = sum(1 for r in R if r["st"] == "X")
    print(f"{k[0]:6d} {k[1]:6d} {k[2]:7d} {len(R):7d} {nx:9d} {statistics.median(w):9.0f} {max(w):10.0f} {statistics.median(rs):10.2f} "
          f"{rs[int(0.9 * (len(rs) - 1))]:7.2f} {rs[-1]:11.2f} {statistics.median(sb) if sb else 0:14.2f} {max(sb) if sb else 0:9.2f} {errs:12d} {num:8d}")
