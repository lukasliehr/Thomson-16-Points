"""Least energy found in the cell of a configuration file of mk16.py (constrained minimisation, SLSQP): an UPPER estimate
of the true minimum of the cell, used only to judge how sharp a bound is.  Starts: the centre configuration of the cell in
its label order, perturbed copies, and the other known stationary configurations in the labels that match the centre best.

usage: oracle16.py CFG.json [CFG.json ...]
"""
import sys, json, os
from fractions import Fraction as F
import numpy as np
import geo16 as g

N = 16
Xs, X2 = g.load_candidate()
Xs = g.relax(Xs)
E0 = g.energy(Xs)
POOL = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:12]]


def centre(meta):
    c = meta.get("centre", "star")
    if c == "star":
        return Xs
    if c == "x2":
        return g.relax(X2)
    if c == "saddle":
        return g.normalize(np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3))
    if c.startswith("stat:"):
        return g.normalize(np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[int(c[5:])])
    if c.startswith("file:"):
        _, pth, idx = c.split(":")
        return g.normalize(np.load(pth).reshape(-1, 16, 3)[int(idx)])
    raise SystemExit("unknown centre")


for path in sys.argv[1:]:
    cfg = json.load(open(path))
    meta = cfg["meta"]
    sizes = cfg["class_sizes"]
    order = meta.get("order", list(range(N)))
    Xc = centre(meta)[order]                      # points in label order: classes 0..k-1 singletons, then the free class
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    lo, hi = -np.ones((N, N)), np.ones((N, N))
    for i in range(N):
        for j in range(i + 1, N):
            a, b = sorted((cls[i], cls[j]))
            l, h = (float(F(x)) for x in cfg["pair_bounds"][f"{a},{b}"])
            lo[i, j] = lo[j, i] = l
            hi[i, j] = hi[j, i] = h
    rng = np.random.default_rng(0)
    starts = [Xc] + [g.normalize(Xc + s * rng.normal(size=Xc.shape)) for s in (0.01, 0.03, 0.03, 0.06, 0.06)]
    for Z in POOL:
        d, perm = g.kabsch_match(Xc, Z)
        starts.append(Z[perm])
    E, X = g.cell_min(lo, hi, starts, maxiter=300)
    Ec = g.energy(Xc)
    print(f"{cfg['name']:40s} centre excess {Ec - E0:+.5f}   least energy found in the cell - E* = {E - E0:+.5f}", flush=True)
