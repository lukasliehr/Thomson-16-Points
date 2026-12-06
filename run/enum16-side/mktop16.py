"""Invariant test cells for the top level at a lower contact threshold (threshold scan of 29 November).

    python mktop16.py OUTDIR a,b,c[,t] [a,b,c[,t] ...]

The cell C(a, b, c) of the contact graph of X*: the 12 edges at 0.4725 in [a, 19/25], the 30 other edges in [b, 19/25],
the 78 other pairs in [-1, c] (a, b, c: fractions as text).  It is invariant under the 24 automorphisms of the graph, so
tbsym.py solves it in about a minute.  Writes OUTDIR/top-a<a>-b<b>-c<c>.json (degree 6, no two-point terms).
With a fourth number t the 12 edges at 0.4725 lie in [a, t] (a cell with three states of a pair: a second threshold
between the weak and the other edges, as in 4.3 of STRATEGY.md); the name then ends in -t<t>.
"""
import json
import os
import sys

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "geo16.py"))]
import geo16 as g  # noqa: E402

ESTAR = 92.911655302544943
out = sys.argv[1]
X, X2 = g.load_candidate()
X = g.relax(X)
G = X @ X.T
kinds = {}
for i in range(16):
    for j in range(i + 1, 16):
        t = G[i, j]
        kinds[(i, j)] = "heavy" if t > 0.53 else ("light" if t > 0.4 else "none")
cnt = {k: sum(1 for v in kinds.values() if v == k) for k in ("light", "heavy", "none")}
assert cnt == dict(light=12, heavy=30, none=78), cnt
for spec in sys.argv[2:]:
    a, b, c = spec.split(",")[:3]
    t = spec.split(",")[3] if spec.count(",") == 3 else "19/25"
    pb = {f"{i},{j}": ([a, t] if k == "light" else [b, "19/25"] if k == "heavy" else ["-1", c]) for (i, j), k in kinds.items()}
    name = (f"top-a{a}-b{b}-c{c}" + (f"-t{t}" if t != "19/25" else "")).replace("/", "_")
    cfg = dict(N=16, name=name, D=6, class_sizes=[1] * 16, pair_bounds=pb, box_products=False, reference=ESTAR,
               meta=dict(Estar=ESTAR, a=a, b=b, c=c, t=t, centre="star", kind="top"))
    json.dump(cfg, open(os.path.join(out, name + ".json"), "w"))
    print(name)
