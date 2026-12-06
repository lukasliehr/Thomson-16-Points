"""Where do the bounds of degree 4 of the candidates lie that a run keeps? (floating point; nothing here is a certificate)

    python skipdist.py THETA RUNREC LEVEL [LEVEL ...] [--solves FILE[,FILE...]]

RUNREC: record folder of a run (rec/enum16/<run>) with cands-L<k>.jsonl.  For every candidate pattern of the level that
the run kept (st "A") and that has its own solve of degree 4 on record at the threshold THETA: the corrected bound of
degree 4 minus E*, in bins, and next to it what a solve of degree 6 on record says (excluded / kept / no solve).  This
is the table from which the limit --tau-lo of a level is chosen: a candidate below the limit is kept without a solve of
degree 6, which pays only where degree 6 would exclude few of them.  In a forecast run (--margins) the kept candidates
are those below the margin, so the table shows how many solves of degree 6 a lower limit would add.
"""
import json
import os
import sys

a = sys.argv[1:]
solves = [os.path.join(os.path.dirname(os.path.abspath(a[1])), "solves.jsonl")]
if "--solves" in a:
    i = a.index("--solves")
    solves = a[i + 1].split(",")
    a = a[:i] + a[i + 2:]
theta, rec, levels = a[0], a[1], [int(x) for x in a[2:]]
S4, S6 = {}, {}
for f in solves:
    for l in open(f):
        try:
            r = json.loads(l)
        except Exception:                                   # a line that is being written
            continue
        if r.get("theta", "2/5") != theta or "safe" not in r:
            continue
        if r["D"] == 4:
            S4[r["key"]] = r
        elif r["D"] == 6:
            S6[r["key"]] = r
edges = [-9.0, -0.10, -0.08, -0.07, -0.06, -0.055, -0.05, -0.045, -0.04, -0.035, -0.03, -0.025, -0.02, 9.0]
for k in levels:
    f = os.path.join(rec, f"cands-L{k:02d}.jsonl")
    if not os.path.exists(f):
        print(f"level {k}: no file {f}")
        continue
    K, how = {}, {}
    for l in open(f):
        x = json.loads(l)
        if x["st"] == "A":
            K[x["k2"]] = x
    own = [q for q in K if q in S4]
    print(f"level {k} of {rec} (theta {theta}): {len(K)} kept candidate patterns, {len(own)} with their own solve of degree 4, "
          f"{sum(1 for q in own if q in S6)} of them with a solve of degree 6")
    print("   bound of degree 4 minus E*    kept candidates   degree 6: excluded   kept   no solve     time of the solves of degree 4 / 6 (h)")
    for lo, hi in zip(edges, edges[1:]):
        Q = [q for q in own if lo <= S4[q]["safe"] < hi]
        if not Q:
            continue
        x = sum(1 for q in Q if q in S6 and S6[q]["st"] == "X")
        al = sum(1 for q in Q if q in S6 and S6[q]["st"] != "X")
        t4 = sum(S4[q]["wall_s"] for q in Q) / 3600
        t6 = sum(S6[q]["wall_s"] for q in Q if q in S6) / 3600
        print(f"   [{lo:+.3f}, {hi:+.3f})            {len(Q):6d}            {x:6d}         {al:6d}   {len(Q) - x - al:6d}          {t4:6.2f} / {t6:6.2f}")
