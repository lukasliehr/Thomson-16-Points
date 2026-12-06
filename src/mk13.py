"""Configurations of labelled cells for N points on S^2 in the format of tb2.py / tbx.py of the proof for 11 points
(typed three-point bound with exact identities on product cells; here used for N = 13 and others, floating point).

usage: mk13.py N OUTDIR
writes
  box-dDDD-D6.json            B(X*, delta): every point a class, all inner products within delta of those of X*
  graph-kKK-D6.json           the first KK points labelled with the contact graph they have in X* (edges: t >= theta,
                              other pairs: t <= theta), the other N - KK points one class without restriction
"""
import sys, os, json
from fractions import Fraction as F
from math import floor, ceil
import numpy as np
import tp

N, out = int(sys.argv[1]), sys.argv[2]
os.makedirs(out, exist_ok=True)
z = np.load(f"../runs/cand/cand_d3_s1_N{N}.npz")
X, Estar = z["Y"], float(z["E"])
G = X @ X.T
iu = np.triu_indices(N, 1)
v = np.sort(G[iu])
cand = [(v[i + 1] - v[i], 0.5 * (v[i] + v[i + 1])) for i in range(len(v) - 1) if -0.6 < v[i] and v[i + 1] < 0.5]
gap, theta = max(cand)
theta = round(theta, 2)
lb, coef = tp.lp_bound(N, 3, 1.0)
cut, _ = tp.lp_slack_cut(N, 3, 1.0, coef, Estar)
TOP = ceil(cut * 100) / 100
DEN = 10000


def frac(x):
    return str(F(int(round(x * DEN)), DEN))


def interval(lo, hi):
    lo = max(floor(lo * DEN) / DEN, -1.0)
    hi = min(ceil(hi * DEN) / DEN, TOP)
    return [frac(lo), frac(hi)]


def write(cfg):
    json.dump(cfg, open(os.path.join(out, cfg["name"] + ".json"), "w"), indent=1)
    print(cfg["name"], "classes", cfg["class_sizes"])


print(f"N={N} E*={Estar:.12f} theta={theta} (gap {gap:.3f}) top={TOP}")
for d in (0.05, 0.10, 0.15):
    pb = {f"{i},{j}": interval(G[i, j] - d, G[i, j] + d) for i in range(N) for j in range(i + 1, N)}
    write(dict(N=N, name=f"box-d{int(round(1000 * d)):03d}-D6", D=6, class_sizes=[1] * N, pair_bounds=pb, box_products=False,
               meta=dict(Estar=Estar, delta=d)))
for k in range(N, 8, -1):
    sizes = [1] * k + ([N - k] if k < N else [])
    pb = {}
    for i in range(k):
        for j in range(i + 1, k):
            pb[f"{i},{j}"] = [frac(theta), frac(TOP)] if G[i, j] >= theta else [frac(-1), frac(theta)]
    if k < N:
        for i in range(k):
            pb[f"{i},{k}"] = [frac(-1), frac(TOP)]
        if N - k >= 2:
            pb[f"{k},{k}"] = [frac(-1), frac(TOP)]
    write(dict(N=N, name=f"graph-k{k:02d}-D6", D=6, class_sizes=sizes, pair_bounds=pb, box_products=False,
               meta=dict(Estar=Estar, theta=theta, labelled=k)))
