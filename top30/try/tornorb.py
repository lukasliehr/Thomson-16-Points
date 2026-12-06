"""Orbits of the torn cells T(p, q) = {u_p >= r, u_q <= -r} under the 24 automorphisms (run from src/ on the server)."""
import os, sys
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(v, "1")
import numpy as np
import geo16 as g
import mkinv16 as mi
c = mi.setup()
G, Gc, GS = c["G"], c.get("Gc"), c["GS"]
A = G >= 0.4
np.fill_diagonal(A, False)
auts = g.automorphisms(A)
print("automorphisms", len(auts), "keys of setup:", sorted(c.keys()))
Pp, Pm = [tuple(p) for p in c["Pp"]], [tuple(p) for p in c["Pm"]]
sw = Pp + Pm
side = {}
for q in auts:
    q = tuple(q)
    fixes = np.abs(G[np.ix_(q, q)] - G).max() < 1e-8          # G[q a, q b] = G[a, b]
    side[q] = bool(fixes)
print("automorphisms that fix G*:", sum(side.values()))
img = lambda q, p: tuple(sorted((q[p[0]], q[p[1]])))
norm = lambda p: tuple(sorted(p))
Pp, Pm = [norm(p) for p in Pp], [norm(p) for p in Pm]
sw = Pp + Pm
# check: P+ mapped to P+ by side-preserving automorphisms, to P- by the others
for q, f in side.items():
    s = {img(q, p) for p in Pp}
    assert s == (set(Pp) if f else set(Pm)), (q, f)
cells = [(p, q) for p in sw for q in sw if p != q]
seen, orbits = {}, []
for cell in cells:
    if cell in seen:
        continue
    orb = set()
    for q, f in side.items():
        a, b = img(q, cell[0]), img(q, cell[1])
        orb.add((a, b) if f else (b, a))                    # a side-swapping automorphism exchanges the roles
    for x in orb:
        seen[x] = len(orbits)
    orbits.append(orb)
typ = lambda cell: ("+" if cell[0] in Pp else "-") + ("+" if cell[1] in Pp else "-")
print("orbits of the 24*23 ordered pairs:", len(orbits), "sizes:", sorted(len(o) for o in orbits))
from collections import Counter
print("orbits by type (first pair towards G*, second towards G'):", Counter("".join(sorted({typ(x) for x in o})) for o in orbits))
p0 = Pp[0]
listed = [(p0, q) for q in Pp[1:] + Pm]
cov = Counter(seen[x] for x in listed)
print("the 23 listed cells T(P+[0], q) lie in", len(cov), "orbits; orbits hit twice:", sum(1 for v in cov.values() if v > 1))
missing = [i for i in range(len(orbits)) if i not in cov]
print("orbits without a listed cell:", len(missing), "types:", Counter("".join(sorted({typ(x) for x in orbits[i]})) for i in missing), "sizes:", [len(orbits[i]) for i in missing])
p1 = Pm[0]
reps = []
for i in missing:
    r = sorted(x for x in orbits[i] if x[0] == p1)
    reps.append(r[0] if r else sorted(orbits[i])[0])
print("representatives of the missing orbits:", reps)
# least energies of the missing cells inside H_0.12 (r = 0.03), as onion.py least does
import json
B_lo, B_hi = mi.hull(c, 0.12)
lw = np.where(A, 0.30, -1.0); hw = np.where(A, 0.76, 0.30)
lo0, hi0 = np.maximum(B_lo, lw), np.minimum(B_hi, hw)
rng = np.random.default_rng(1)
base = [c["X"], c["Xc"], c["S"]]
starts = base + [g.normalize(Z + sg * rng.normal(size=Z.shape)) for Z in base for sg in (0.02, 0.05, 0.08, 0.12)]
def cut(p, q, r=0.03):
    lo, hi = lo0.copy(), hi0.copy()
    if p in Pp: lo[p] = lo[p[::-1]] = max(lo[p], GS[p] + r)
    else:       hi[p] = hi[p[::-1]] = min(hi[p], GS[p] - r)
    if q in Pp: hi[q] = hi[q[::-1]] = min(hi[q], GS[q] - r)
    else:       lo[q] = lo[q[::-1]] = max(lo[q], GS[q] + r)
    return lo, hi
out = []
for (p, q) in reps:
    lo, hi = cut(p, q)
    E, X = g.cell_min(lo, hi, starts)
    out.append((p, q, None if X is None else E - c["E"], len(orbits[seen[(p, q)]])))
    print("missing cell T(%s, %s): least energy - E* = %s (orbit of %d)" % (p, q, "none found" if X is None else "%.6f" % (E - c["E"]), len(orbits[seen[(p, q)]])), flush=True)
for q in (Pp[1], Pm[0], Pm[1]):
    lo, hi = cut(p0, q)
    E, X = g.cell_min(lo, hi, starts)
    print("listed cell T(%s, %s) for comparison: %s" % (p0, q, "none" if X is None else "%.6f" % (E - c["E"])), flush=True)
