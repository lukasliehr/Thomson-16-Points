"""Least energies on the cells of the cover of the hull box between the two copies of G* (floating point; evidence only).

Hull H: smallest box containing B(G*, 0.12) and B(G', 0.12).  The 24 "swapped" pairs (12 at 0.0019 and 12 at -0.1651 in G*,
exchanged in G', all at -0.0838 at the T_d saddle) split H into the middle cell (all 24 within r of the saddle value) and
side cells (one swapped pair beyond r).  For the side cell Q+ = {the first pair at 0.0019 is above its saddle value by more
than r} this program finds the least energy on slabs "Q+ and one more pair at distance 0.12 or more from its value in G*".

usage: side16.py [r=0.05]
"""
import sys, os
import numpy as np
import geo16 as g

r = float(sys.argv[1]) if len(sys.argv) > 1 else 0.05
X, _ = g.load_candidate()
X = g.relax(X)
G = X @ X.T
E = g.energy(X)
A = g.contact(X, 0.40)
p = [q for q in g.automorphisms(A) if np.abs(G[np.ix_(q, q)] - G).max() > 1e-8][0]
Gm = G[np.ix_(p, p)]
S = g.normalize(np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3))
d, perm = g.kabsch_match(X, S)
Ss = S[perm]
GS = Ss @ Ss.T
Xa, Xb = X[np.argsort(p)], X[list(p)]
Xcopy = Xa if np.abs(Xa @ Xa.T - Gm).max() < 1e-8 else Xb
print("configuration of the copy found:", np.abs(Xcopy @ Xcopy.T - Gm).max() < 1e-8)
Pp = [(i, j) for i in range(16) for j in range(i + 1, 16) if abs(G[i, j] - 0.0019) < 1e-3]
Pm = [(i, j) for i in range(16) for j in range(i + 1, 16) if abs(G[i, j] + 0.1651) < 1e-3]
Ed = [(i, j) for i in range(16) for j in range(i + 1, 16) if abs(G[i, j] - 0.4725) < 1e-3]
lo0 = np.minimum(G, Gm) - 0.12
hi0 = np.minimum(np.maximum(G, Gm) + 0.12, 0.76)
rng = np.random.default_rng(0)
starts0 = [X, Xcopy, Ss] + [g.normalize(Z + 0.03 * rng.normal(size=Z.shape)) for Z in (X, Xcopy, Ss, Ss)]
p0 = Pp[0]
tests = [("pair at 0.0019", q) for q in Pp[1:5]] + [("pair at -0.1651", q) for q in Pm[:4]] + [("edge at 0.4725", q) for q in Ed[:2]]
vals = []
for kind, q in tests:
    for side in (+1, -1):
        lo, hi = lo0.copy(), hi0.copy()
        lo[p0] = lo[p0[::-1]] = GS[p0] + r
        if side > 0:
            lo[q] = lo[q[::-1]] = G[q] + 0.12
        else:
            hi[q] = hi[q[::-1]] = G[q] - 0.12
        if lo[q] >= hi[q]:
            continue
        Em, Xm = g.cell_min(lo, hi, starts0, maxiter=250)
        if np.isfinite(Em):
            vals.append(Em - E)
        print(f"{kind} {q} {'above' if side > 0 else 'below'}: least energy - E* = " + (f"{Em - E:.5f}" if np.isfinite(Em) else "no configuration found"), flush=True)
if vals:
    print(f"smallest {min(vals):.5f}, median {np.median(vals):.5f}")
