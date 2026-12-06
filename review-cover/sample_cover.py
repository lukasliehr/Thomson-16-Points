"""Reviewer's sampling test of the cover (independent of covercheck.py and of exact_cover.py's box images).

Random symmetric matrices x with every entry in its interval of W (they need not be Gram matrices: the claim is about
boxes).  Membership is tested by the definition, without building image boxes:
    x is covered  iff  for some automorphism g and some cell C of the list (or the near cell):
                       the relabelled matrix x'[a, b] = x[g a, g b] lies in C.
Units: 1/20000, so that values strictly between two grid values k/10000 exist.

    python3 sample_cover.py candidate SEED NPOINTS
    python3 sample_cover.py graph gNNN SEED NPOINTS

Sampling regimes (the first letter is printed in the summary):
  U  every pair uniform in its interval of W
  P  every pair: a random "piece" between consecutive ends of cells (all images), then its midpoint, or one of its ends,
     or one unit inside an end
  E  every pair at an end of W or at an end of some image, chosen at random (points on many boundaries at once)
  S  sparse: a base point inside the first nested box / inside N+ and N- at once (candidate), or a point with every pair
     in one random cell (graph), then 1 to 4 random pairs moved to a random value of kind P
  H  (candidate) a point of a random nested box H_b (uniform or at ends), then 1 to 3 pairs pushed to the ends of the
     next box or of W
  C  (candidate) the swapped pairs at, or one unit beside, the cuts of N+ / N-; the other pairs anywhere in hull0.12
  T  (candidate) "torn": every swapped pair inside N+ and N- at once, except one pair p outside N- and one pair q != p
     outside N+ (just beyond the cut, anywhere beyond it, or at the far end); the other pairs anywhere in hull0.12
  O  (candidate) "one out": a point of a nested box H_b (uniform, or at its ends), and exactly one pair beyond its
     interval of H_b (just beyond, anywhere up to the end of the next box, or up to the end of W)
"""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *


def setup_candidate():
    near, hulls, slabs, torn = candidate_lists()
    W = load(hulls[-1])
    drop = [d for d in os.environ.get("DROP", "").split(",") if d]          # sanity tests: leave cells out
    names = [f for f in [near] + slabs + torn if not any(d in os.path.basename(f) for d in drop)]
    assert names[0] == near
    cells = [load(f) for f in names]
    Q = [load(f) for f in hulls]
    return W, cells, names, Q


def setup_graph(name):
    whole, files = graph_lists()[name]
    drop = [d for d in os.environ.get("DROP", "").split(",") if d]
    files = [f for f in files if not any(d in os.path.basename(f) for d in drop)]
    W = load(whole)
    return W, [load(f) for f in files], files, [W]


def cut_points(W, cells, sigmas):
    """For every pair: the sorted ends of W and of all images of cells that lie inside the interval of W."""
    pts = [set((W[0][i], W[1][i])) for i in range(NP)]
    for lo, hi in cells:
        for s in sigmas:                                    # image under g: entry i goes to s[i]
            for i in range(NP):
                j = s[i]
                for v in (lo[i], hi[i]):
                    if W[0][j] < v < W[1][j]:
                        pts[j].add(v)
    return [sorted(p) for p in pts]


def covered(x, cells, sigmas):
    """Index (cell, automorphism) of the first cell that holds a relabelling of x, or None."""
    for gi, s in enumerate(sigmas):
        y = [x[s[i]] for i in range(NP)]                    # y[a,b] = x[g a, g b]
        for ci, (lo, hi) in enumerate(cells):
            ok = True
            for i in range(NP):
                v = y[i]
                if v < lo[i] or v > hi[i]:
                    ok = False
                    break
            if ok:
                return ci, gi
    return None


def kindP(rng, cp):
    k = rng.randrange(len(cp) - 1)
    a, b = cp[k], cp[k + 1]
    r = rng.random()
    if r < 0.4 or b - a < 2:
        return (a + b) // 2 if (b - a) >= 2 and r < 0.4 else rng.choice((a, b))
    if r < 0.6:
        return a
    if r < 0.8:
        return b
    return rng.choice((a + 1, b - 1))


def main():
    mode = sys.argv[1]
    if mode == "candidate":
        seed, npts = int(sys.argv[2]), int(sys.argv[3])
        W, cells, names, Q = setup_candidate()
        tag = "candidate"
    else:
        gname, seed, npts = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        W, cells, names, Q = setup_graph(gname)
        tag = gname
    rng = random.Random(seed)
    aut = automorphisms(graph_of(W))
    sigmas = [perm_on_pairs(g) for g in aut]
    cps = cut_points(W, cells, sigmas)
    if mode == "candidate":
        NPb = cells[0]
        NM = image(NPb, [g for g in aut if image(NPb, g) != NPb][0])
        Q0 = Q[0]
        sw = [i for i in range(NP) if (NPb[0][i], NPb[1][i]) != (Q0[0][i], Q0[1][i])]
        mid = ([max(Q0[0][i], NPb[0][i], NM[0][i]) for i in range(NP)], [min(Q0[1][i], NPb[1][i], NM[1][i]) for i in range(NP)])
        assert all(mid[0][i] < mid[1][i] for i in range(NP))
        regimes = "UPESHCTO"
    else:
        regimes = "UPES"
    stats = {r: [0, 0] for r in regimes}                    # regime -> [points, uncovered]
    usedcells = set()
    bad = []
    t0 = time.time()
    for n in range(npts):
        r = regimes[n % len(regimes)]
        if r == "U":
            x = [rng.randint(W[0][i], W[1][i]) for i in range(NP)]
        elif r == "P":
            x = [kindP(rng, cps[i]) for i in range(NP)]
        elif r == "E":
            x = [rng.choice(cps[i]) for i in range(NP)]
        elif r == "S":
            if mode == "candidate":
                base = mid if rng.random() < 0.7 else Q0
                x = [rng.randint(base[0][i], base[1][i]) for i in range(NP)]
            else:
                lo, hi = cells[rng.randrange(len(cells))]
                s = sigmas[rng.randrange(len(sigmas))]
                x = [None] * NP
                for i in range(NP):
                    x[s[i]] = rng.randint(lo[i], hi[i])
            for _ in range(rng.randint(1, 4)):
                i = rng.randrange(NP)
                x[i] = kindP(rng, cps[i])
        elif r == "H":
            j = rng.randrange(len(Q) - 1)
            if rng.random() < 0.5:
                x = [rng.randint(Q[j][0][i], Q[j][1][i]) for i in range(NP)]
            else:
                x = [rng.choice((Q[j][0][i], Q[j][1][i], (Q[j][0][i] + Q[j][1][i]) // 2)) for i in range(NP)]
            for _ in range(rng.randint(1, 3)):
                i = rng.randrange(NP)
                jj = rng.choice((j + 1, len(Q) - 1))
                x[i] = rng.choice((Q[jj][0][i], Q[jj][1][i], Q[j][0][i] - 1 if Q[j][0][i] > W[0][i] else W[0][i],
                                   Q[j][1][i] + 1 if Q[j][1][i] < W[1][i] else W[1][i]))
        elif r == "C":
            x = [rng.randint(Q0[0][i], Q0[1][i]) for i in range(NP)]
            k = rng.choice((1, 2, 3, 6, 12, 24))
            for i in (sw if k == 24 else rng.sample(sw, k)):
                cuts = [v for v in (NPb[0][i], NPb[1][i], NM[0][i], NM[1][i]) if Q0[0][i] < v < Q0[1][i]]
                c = rng.choice(cuts)
                x[i] = c + rng.choice((-2, -1, 0, 1, 2))
            if rng.random() < 0.5:                          # the others in the band between the cuts
                for i in sw:
                    if rng.random() < 0.8:
                        x[i] = rng.randint(mid[0][i], mid[1][i])
                for i in rng.sample(sw, rng.choice((2, 3))):
                    cuts = [v for v in (NPb[0][i], NPb[1][i], NM[0][i], NM[1][i]) if Q0[0][i] < v < Q0[1][i]]
                    c = rng.choice(cuts)
                    x[i] = c + rng.choice((-2, -1, 0, 1, 2))
        elif r == "T":
            pe = rng.choice((0.0, 0.0, 0.0, 0.02, 0.3))      # share of the other pairs put at an end of hull0.12 (there the
            x = [rng.randint(Q0[0][i] + 1, Q0[1][i] - 1) if rng.random() >= pe else rng.choice((Q0[0][i], Q0[1][i]))
                 for i in range(NP)]                         # slabs of the first shell overlap the hull by 1/10000)
            pm = rng.choice((0.0, 0.0, 0.0, 0.05))           # share of the swapped pairs put exactly at a cut (the torn cells
            for i in sw:                                     # overlap N+ and N- by 1/10000 there, so such a pair counts as "far")
                x[i] = rng.randint(mid[0][i] + 3, mid[1][i] - 3) if rng.random() >= pm else rng.choice((mid[0][i], mid[1][i]))
            p, q = rng.sample(sw, 2)
            for i, C in ((p, NM), (q, NPb)):                # i outside the box C: beyond its cut
                if C[0][i] > Q0[0][i]:                      # C cuts from below: outside = [Q0lo, Clo)
                    x[i] = rng.choice((C[0][i] - 1, rng.randint(Q0[0][i] + 1, C[0][i] - 1), Q0[0][i] + 1, Q0[0][i]))
                else:
                    x[i] = rng.choice((C[1][i] + 1, rng.randint(C[1][i] + 1, Q0[1][i] - 1), Q0[1][i] - 1, Q0[1][i]))
        elif r == "O":
            j = rng.randrange(len(Q) - 1)
            pe = rng.choice((0.0, 0.0, 0.0, 0.02, 1.0))
            x = [rng.randint(Q[j][0][i] + 1, Q[j][1][i] - 1) if rng.random() >= pe else rng.choice((Q[j][0][i], Q[j][1][i]))
                 for i in range(NP)]
            if j == 0 and rng.random() < 0.8:               # stay inside N+ so that only the slab can cover the point
                for i in sw:
                    x[i] = rng.randint(max(Q0[0][i], NPb[0][i]), min(Q0[1][i], NPb[1][i]))
            for _try in range(50):
                i = rng.randrange(NP)
                jj = rng.choice((j + 1, len(Q) - 1))
                opts = []
                if Q[jj][0][i] < Q[j][0][i]:
                    opts += [Q[j][0][i] - 1, rng.randint(Q[jj][0][i], Q[j][0][i] - 1), Q[jj][0][i]]
                if Q[jj][1][i] > Q[j][1][i]:
                    opts += [Q[j][1][i] + 1, rng.randint(Q[j][1][i] + 1, Q[jj][1][i]), Q[jj][1][i]]
                if opts:
                    x[i] = rng.choice(opts)
                    break
        assert all(W[0][i] <= x[i] <= W[1][i] for i in range(NP)), "sample left W"
        stats[r][0] += 1
        hit = covered(x, cells, sigmas)
        if hit is None:
            stats[r][1] += 1
            if len(bad) < 5:
                bad.append((r, x))
        else:
            usedcells.add(hit[0])
    print(f"{tag} seed {seed}: {npts} points in {time.time() - t0:.0f} s; automorphisms {len(aut)}; cells {len(cells)}"
          f" (cells hit first by some point: {len(usedcells)}); pieces per pair: {min(len(c) - 1 for c in cps)} to {max(len(c) - 1 for c in cps)}")
    for r in regimes:
        print(f"   regime {r}: {stats[r][0]} points, uncovered {stats[r][1]}")
    for r, x in bad:
        print("   UNCOVERED point of regime", r, ":", [(PAIRS[i], fmt(x[i])) for i in range(NP)])
    return 1 if any(v[1] for v in stats.values()) else 0


if __name__ == "__main__":
    sys.exit(main())
