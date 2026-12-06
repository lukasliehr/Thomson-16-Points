"""Orbits of the symmetry group of X* (T, order 12) and of its subgroups on the 16 points: which sets of free points keep
which symmetry (for mk16.py partial / tbsym.py).   usage: orb16.py"""
import numpy as np
import geo16 as g
X, _ = g.load_candidate()
X = g.relax(X)
G = X @ X.T
A = g.contact(X, 0.40)
sym = [p for p in g.automorphisms(A) if np.abs(G[np.ix_(p, p)] - G).max() < 1e-8]
hubs = [i for i in range(16) if A[i].sum() == 6]
print("hubs:", hubs)
def order(p):
    q, k = list(p), 1
    while q != list(range(16)):
        q = [p[i] for i in q]; k += 1
    return k
for p in sym:
    o = order(p)
    fixed = [i for i in range(16) if p[i] == i]
    cyc, seen = [], set()
    for i in range(16):
        if i not in seen:
            c = [i]; j = p[i]
            while j != i:
                c.append(j); j = p[j]
            seen.update(c); cyc.append(c)
    print("order", o, "fixed", fixed, "cycles", [c for c in cyc if len(c) > 1])
for h in hubs:
    print("hub", h, "neighbours", [j for j in range(16) if A[h, j]], "values", np.round(G[h][A[h]], 4))
