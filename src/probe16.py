"""What is the configuration of least energy on a slab of the merged cell?  (diagnosis; floating point)

Merged cell: the contact cell of X* (theta = 0.40) with the 12 edges at 0.4725 free in [-1, top].  The program minimises the
energy on the slab "pair (I, J) at most V" (or "at least V" with a fourth argument `up`) of that cell and describes the minimiser: its excess energy,
the pairs of the cell that are at a wall, its contact graph compared with that of X*, its distance to X* in the given labels
and after the best relabelling, and where an unconstrained relaxation leads.

usage: probe16.py I J V [up]
"""
import sys, os
import numpy as np
import geo16 as g
import mkinv16 as mi

N = 16
c = mi.setup()
G, E0 = c["G"], c["E"]
i0, j0, V = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
up = len(sys.argv) > 4 and sys.argv[4] == "up"
A = G >= 0.40
np.fill_diagonal(A, False)
weak = np.abs(G - 0.4725) < 1e-3
lo = np.where(A, 0.40, -1.0)
hi = np.where(A, mi.TOP, 0.40)
lo[weak] = -1.0
if up:
    lo[i0, j0] = lo[j0, i0] = V
else:
    hi[i0, j0] = hi[j0, i0] = V
rng = np.random.default_rng(0)
path = mi.valley(c)
starts = [c["X"], c["Xc"], c["S"]] + path[1::max(1, len(path) // 6)] + [g.normalize(Z + s * rng.normal(size=Z.shape)) for Z in (c["X"], c["Xc"], c["S"]) for s in (0.03, 0.08)]
pool = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:8]]
for Z in pool[1:]:
    d, pm = g.kabsch_match(c["X"], Z)
    starts.append(Z[pm])
best = (np.inf, None, -1)
for n, Y in enumerate(starts):
    Em, Xm = g.cell_min(lo, hi, [Y], maxiter=250)
    if np.isfinite(Em):
        print(f"  start {n}: least energy - E* = {Em - E0:.5f}")
        if Em < best[0]:
            best = (Em, Xm, n)
Em, Y, n = best
GY = Y @ Y.T
IU = g.IU
print(f"slab: pair ({i0}, {j0}) {'>=' if up else '<='} {V}; least energy - E* = {Em - E0:.5f} (from start {n})")
print(f"sup-distance to G* in these labels {np.abs(GY - G)[IU].max():.4f}, to the copy {np.abs(GY - c['Gm'])[IU].max():.4f}, to the saddle {np.abs(GY - c['GS'])[IU].max():.4f}")
d, pm = g.kabsch_match(c["X"], Y)
print(f"sup-distance to G* after the best relabelling {d:.4f}; that relabelling is {'the identity' if list(pm) == list(range(N)) else list(map(int, pm))}")
# the contact graph of X* carried to the labels of the minimiser (pm[i] = point of the minimiser matched to point i of X*)
orig = {(i, j) for i in range(N) for j in range(i + 1, N) if A[i, j]}
img = {tuple(sorted((int(pm[i]), int(pm[j])))) for (i, j) in orig}
gone, new = sorted(orig - img), sorted(img - orig)
print(f"contact graph of X* in the labelling of the minimiser: it has {len(img & orig)} edges in common with the contact graph of X*; "
      f"edges of X* that it lacks: {gone} (values in G*: {[round(float(G[p]), 4) for p in gone]}); edges that it has in addition: {new} "
      f"(values in the minimiser: {[round(float(GY[p]), 4) for p in new]})")
sym = [q for q in g.automorphisms(A) if np.abs(G[np.ix_(q, q)] - G).max() < 1e-8]
gs = set(gone)
stab = [q for q in sym if {tuple(sorted((int(q[i]), int(q[j])))) for (i, j) in gs} == gs]


def order(q):
    r, n = list(q), 1
    while r != list(range(N)):
        r = [q[x] for x in r]
        n += 1
    return n


print(f"symmetries of G* that map the set of lacking edges to itself: {len(stab)}, of orders {sorted(order(q) for q in stab)}")
AY = GY >= 0.40
np.fill_diagonal(AY, False)
miss = [(i, j) for i in range(N) for j in range(i + 1, N) if A[i, j] and not AY[i, j]]
extra = [(i, j) for i in range(N) for j in range(i + 1, N) if AY[i, j] and not A[i, j]]
print(f"contact graph: {int(AY.sum()) // 2} edges; edges of X* that are missing: {[(p, round(float(GY[p]), 4)) for p in miss]}; new edges: {extra}")
wall = [(i, j, round(float(GY[i, j]), 4)) for i in range(N) for j in range(i + 1, N) if min(GY[i, j] - lo[i, j], hi[i, j] - GY[i, j]) < 1e-6]
print(f"pairs at a wall of the cell: {wall}")
print(f"degrees of the contact graph: {sorted(AY.sum(1).tolist())}")
Z = g.relax(Y)
dz, _ = g.kabsch_match(c["X"], Z)
print(f"unconstrained relaxation from it: E - E* = {g.energy(Z) - E0:.6f}, sup-distance to G* after the best relabelling {dz:.5f}")
