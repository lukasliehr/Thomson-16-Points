"""The "twilight" cells of a graph on 16 vertices: what it costs, in least energy, to have an edge between the contact
threshold theta and a second threshold s.  Constrained minimisation (an UPPER estimate of each minimum); floating point;
evidence only.

    python twil.py SAMP.json RANK [s=2/5] [starts=6] [ORDER.json]                     (run it from src/)

For the graph of rank RANK of a sample of samp30.py (0: the candidate's graph) it prints
  H     least energy of the cell with every edge in [s, top] and every other pair in [-1, theta]
  W_e   for one edge e of every orbit of the automorphism group: least energy of the cell with e in [theta, s] and
        the other pairs as in the whole cell (edges in [theta, top])
  Q_i   the same edges in the order of decreasing W_e ("caterpillar"): e_i in [theta, s], the edges before it in
        [s, top], the edges after it in [theta, top]
all minus E*.  A cover of the whole cell by H and the Q_i needs each of them excluded by a bound; the bound of degree 6
is below the least energy by a gap that grows with the number of edges left in [theta, top] (10.3 of STRATEGY.md).
"""
import json
import os
import sys
from fractions import Fraction as F

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):       # before numpy: one thread, or the
    os.environ.setdefault(_v, "1")                                             # linear algebra spins on every core
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import geo16 as g  # noqa: E402

N = 16
TOP = 0.76


def main():
    d = json.load(open(sys.argv[1]))
    rank = int(sys.argv[2])
    s = float(F(sys.argv[3])) if len(sys.argv) > 3 else 0.4
    nst = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    theta = d["theta"]
    rows = sorted(((r["eps"], k) for k, r in d["graphs"].items() if r["eps"] is not None))
    eps, key = rows[rank]
    r = d["graphs"][key]
    X = np.array(r["X"])
    G = X @ X.T
    n, adj, _ = e.pat_of_key(key)
    A = np.zeros((N, N), bool)
    for i in range(N):
        for j in e.bits(adj[i]):
            A[i, j] = True
    auts = g.automorphisms(A)
    Estar = d["Estar"]
    rng = np.random.default_rng(rank)
    starts = [X] + [g.normalize(X + sg * rng.normal(size=X.shape)) for sg in np.linspace(0.01, 0.08, nst - 1)]
    lo0 = np.where(A, theta, -1.0)
    hi0 = np.where(A, TOP, theta)

    def least(lo, hi):
        E, Y = g.cell_min(lo, hi, starts)
        return (E - Estar) if Y is not None else float("inf")

    print(f"graph of rank {rank}: {int(A.sum()) // 2} edges, {len(auts)} automorphisms, least energy of the whole cell {eps:.4f}; theta {theta}, s {s}")
    loH = np.where(A, s, -1.0)
    print(f"   H (every edge at least s): {least(loH, hi0):.4f}")
    seen, reps = set(), []
    for i in range(N):
        for j in range(i + 1, N):
            if A[i, j] and (i, j) not in seen:
                orb = {tuple(sorted((p[i], p[j]))) for p in auts}
                seen |= orb
                stab = sum(1 for p in auts if tuple(sorted((p[i], p[j]))) == (i, j))
                reps.append((i, j, len(orb), stab))
    W = []
    for (i, j, no, stab) in reps:
        hi = hi0.copy()
        hi[i, j] = hi[j, i] = s
        W.append((least(lo0, hi), i, j, no, stab))
    W.sort(reverse=True)
    print("   edge (value in the minimiser)  orbit  stabiliser   W_e      Q_i (edges above it in the list at least s)")
    lo = lo0.copy()
    for (w, i, j, no, stab) in W:
        hi = hi0.copy()
        hi[i, j] = hi[j, i] = s
        q = least(lo, hi)
        print(f"   ({i:2d},{j:2d})  {G[i, j]:.4f}                 {no:3d}   {stab:3d}        {w:.4f}   {q:.4f}")
        for p in auts:                                   # the whole orbit of this edge is at least s from here on
            a, b = sorted((p[i], p[j]))
            lo[a, b] = lo[b, a] = s
    print(f"   cells: 1 + {len(W)} up to the automorphisms of the graph ({1 + int(A.sum()) // 2} without them)")
    if len(sys.argv) > 5:                                # the order of the edge orbits, for gcell.py (modes q and hs)
        out = []
        for (w, i, j, no, stab) in W:
            orb = sorted({tuple(sorted((p[i], p[j]))) for p in auts})
            out.append(dict(rep=[i, j], value=float(G[i, j]), W=w, orbit=[list(x) for x in orb], stabiliser=stab))
        json.dump(dict(key=key, rank=rank, eps=eps, theta=theta, s=s, automorphisms=len(auts), order=out), open(sys.argv[5], "w"))


if __name__ == "__main__":
    main()
