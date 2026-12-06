#!/usr/bin/env python3
"""Exact check that a list of cells covers the contact cell W of the candidate's graph (standard library only).

    python3 covercheck.py --near NEAR.json --boxes Q0.json Q1.json ... Qm.json --cells CELL.json [CELL.json ...]
                          [--theta 3/10] [--top 19/25] [--quiet]

Every file is a configuration file of a cell with 16 labelled points: key "pair_bounds", a closed interval with rational
ends (written as fractions) for each of the 120 pairs.  A cell is the box of all symmetric matrices with these
intervals; a relabelling g maps the box C to g.C with (g.C)[g a, g b] = C[a, b].

What is verified, in exact rational arithmetic and from these files alone:

 (1) Qm is W: every pair has the interval [theta, top] ("edge") or [-1, theta].  Gamma = the graph of the edges; Aut = all
     its automorphisms (found by backtracking).  The files Q0, ..., Qm are nested boxes, each mapped to itself by Aut.
 (2) LAYERS.  For j = 1, ..., m, every pair p and each side on which Qj reaches beyond Q(j-1) at p: the box
         A(j, p, side) = { x in Qj : x_p between the end of Q(j-1) and the end of Qj on that side }
     is contained in g.C for some cell C of the list and some g in Aut.  Then every point of Qj outside Q(j-1) lies in
     such a g.C (it has a pair outside its interval of Q(j-1), on one side).  Nothing else is assumed about the boxes
     Qj: they are a hint, and any nested boxes for which the checks pass prove the same.  (A slab of a thick shell
     passes for the layers it spans; if it is replaced by its two halves, those pass.)
     "Contained in g.C for some cell" is tested first for one cell; if no single cell contains the box, a cell that
     overlaps it is taken away and what is left of the box (at most two boxes for every pair in which that cell does
     not contain it) is tested in the same way.  So a cell may be replaced by any subdivision of it (an interval of
     one pair cut in two, and again), here and in (3).
 (3) THE CORE Q0.  NEAR is the cell N+ around the candidate.  Its images under Aut are two boxes, N+ and N-.  For
     every pair, N+ contains the interval of Q0 or cuts it from one side only; the pairs that are cut are the "swapped
     pairs".  A point of Q0 outside N+ has a swapped pair p beyond the cut of N+; a point outside N- has a swapped pair
     q beyond the cut of N-.  The check: no pair can be beyond both cuts at once, and for all p != q the box
         V(p, q) = { x in Q0 : x_p beyond (or at) the cut of N+, x_q beyond (or at) the cut of N- }
     is contained in g.C for some cell C of the list and some g in Aut.

Second form, for a graph that is not the candidate's (its whole cell has to be excluded):

    python3 covercheck.py --graph WHOLE.json --cells CELL.json [CELL.json ...]

WHOLE is the contact cell W of the graph (every pair [theta, top] or [-1, theta]); Aut = the automorphisms of the graph.
The ends of the intervals of all images g.C that lie strictly inside the interval of W cut each pair into pieces; W is
the union of the products of pieces, and the check is that every such product is contained in one g.C (at most
2^20 products are accepted).  Conclusion: W is contained in the union of the g.C.

Conclusion printed as "COVER VERIFIED":  W is contained in the union of the boxes g.N+ and g.C, g in Aut, C in the list.
With a certificate E > E~ on every C of the list (E is invariant under relabelling) it follows that a configuration of W
with E <= E~ lies in g.N+ for some g, that is, it can be relabelled so that its Gram matrix lies in N+.

The program lists the cells of the list that were not needed, and every box of (2) and (3) that no cell contains.
Exit status 0 only if everything passed.
"""
import argparse
import json
import sys
from fractions import Fraction as F
from math import lcm

N = 16
PAIRS = [(a, b) for a in range(N) for b in range(a + 1, N)]
PIDX = {p: i for i, p in enumerate(PAIRS)}


def load(path):
    """The box of a configuration file: two lists of 120 fractions (lower and upper ends)."""
    c = json.load(open(path))
    assert c.get("class_sizes") == [1] * N, f"{path}: not a cell with 16 labelled points"
    pb = c["pair_bounds"]
    lo, hi = [None] * len(PAIRS), [None] * len(PAIRS)
    for k, v in pb.items():
        a, b = sorted(int(x) for x in k.split(","))
        i = PIDX[(a, b)]
        assert lo[i] is None, f"{path}: pair {k} twice"
        lo[i], hi[i] = F(str(v[0])), F(str(v[1]))
        assert lo[i] <= hi[i], f"{path}: empty interval at {k}"
    assert all(x is not None for x in lo), f"{path}: a pair is missing"
    return lo, hi


def automorphisms(adj):
    deg = [sum(r) for r in adj]
    out, p, used = [], [-1] * N, [False] * N

    def rec(a):
        if a == N:
            out.append(tuple(p))
            return
        for c in range(N):
            if used[c] or deg[c] != deg[a]:
                continue
            if all(adj[a][b] == adj[c][p[b]] for b in range(a)):
                p[a], used[c] = c, True
                rec(a + 1)
                p[a], used[c] = -1, False
    rec(0)
    return out


def image(box, g):
    lo, hi = box
    lo2, hi2 = [None] * len(PAIRS), [None] * len(PAIRS)
    for i, (a, b) in enumerate(PAIRS):
        x, y = g[a], g[b]
        j = PIDX[(x, y) if x < y else (y, x)]
        lo2[j], hi2[j] = lo[i], hi[i]
    return lo2, hi2


def inside(A, D):
    """Is the box A contained in the box D?"""
    alo, ahi = A
    dlo, dhi = D
    for i in range(len(PAIRS)):
        if alo[i] < dlo[i] or ahi[i] > dhi[i]:
            return False
    return True


def graph_mode(a, theta, top, say):
    import itertools
    raw = {f: load(f) for f in [a.graph] + a.cells}
    den = 1
    for lo, hi in raw.values():
        for x in lo + hi:
            den = lcm(den, x.denominator)
    den = lcm(den, theta.denominator, top.denominator)
    toint = lambda box: ([int(x * den) for x in box[0]], [int(x * den) for x in box[1]])
    W = toint(raw[a.graph])
    th, tp, m1 = int(theta * den), int(top * den), -den
    ok = True
    adj = [[False] * N for _ in range(N)]
    for i, (x, y) in enumerate(PAIRS):
        if (W[0][i], W[1][i]) == (th, tp):
            adj[x][y] = adj[y][x] = True
        elif (W[0][i], W[1][i]) != (m1, th):
            print(f"FAIL: {a.graph} is not a whole contact cell at the pair {x},{y}")
            ok = False
    aut = automorphisms(adj)
    say(f"the cell of the graph: {sum(map(sum, adj)) // 2} edges, degrees {sorted(sum(r) for r in adj)}, {len(aut)} automorphisms")
    imgs = []
    for f in a.cells:
        seen = set()
        for g in aut:
            im = image(toint(raw[f]), g)
            key = (tuple(im[0]), tuple(im[1]))
            if key not in seen:
                seen.add(key)
                imgs.append((f, im))
    cuts = []                                              # for every pair: the sorted ends of its pieces
    for i in range(len(PAIRS)):
        pts = {W[0][i], W[1][i]}
        for f, im in imgs:
            for v in (im[0][i], im[1][i]):
                if W[0][i] < v < W[1][i]:
                    pts.add(v)
        cuts.append(sorted(pts))
    cutpairs = [i for i in range(len(PAIRS)) if len(cuts[i]) > 2]
    nprod = 1
    for i in cutpairs:
        nprod *= len(cuts[i]) - 1
    say(f"{len(a.cells)} cells, {len(imgs)} different images; {len(cutpairs)} pairs are cut; {nprod} products of pieces")
    if nprod > 2 ** 20:
        print("FAIL: too many products of pieces for this program")
        return 1
    used, bad = {}, 0
    for choice in itertools.product(*[range(len(cuts[i]) - 1) for i in cutpairs]):
        lo, hi = list(W[0]), list(W[1])
        for i, c in zip(cutpairs, choice):
            lo[i], hi[i] = cuts[i][c], cuts[i][c + 1]
        for f, im in imgs:
            if inside((lo, hi), im):
                used[f] = used.get(f, 0) + 1
                break
        else:
            bad += 1
            if bad <= 5:
                print("FAIL: no cell contains the product with " + ", ".join(
                    f"{PAIRS[i]} in [{F(cuts[i][c], den)}, {F(cuts[i][c + 1], den)}]" for i, c in zip(cutpairs, choice)))
    unused = [f for f in a.cells if f not in used]
    say(f"products without a cell: {bad}; cells needed: {len(used)}; not needed: {len(unused)}")
    for f in unused:
        say(f"    not needed: {f}")
    ok = ok and bad == 0
    print("COVER VERIFIED: the cell of the graph is contained in the union of the images of the cells of the list" if ok
          else "COVER NOT VERIFIED")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--near")
    ap.add_argument("--boxes", nargs="+")
    ap.add_argument("--graph")
    ap.add_argument("--cells", nargs="+", required=True)
    ap.add_argument("--theta", default="3/10")
    ap.add_argument("--top", default="19/25")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    theta, top = F(a.theta), F(a.top)
    say = (lambda *x: None) if a.quiet else print
    ok = True
    if a.graph:
        return graph_mode(a, theta, top, say)
    assert a.near and a.boxes, "give --near and --boxes, or --graph"

    # ---- integers instead of fractions: one common denominator for every end that occurs (exact)
    raw = {f: load(f) for f in [a.near] + a.boxes + a.cells}
    den = 1
    for lo, hi in raw.values():
        for x in lo + hi:
            den = lcm(den, x.denominator)
    den = lcm(den, theta.denominator, top.denominator)
    toint = lambda box: ([int(x * den) for x in box[0]], [int(x * den) for x in box[1]])
    B = {f: toint(b) for f, b in raw.items()}
    th, tp, m1 = int(theta * den), int(top * den), -den
    say(f"common denominator of all interval ends: {den}")

    # ---- (1) W, the graph, its automorphisms, the nested boxes
    Q = [B[f] for f in a.boxes]
    W = Q[-1]
    adj = [[False] * N for _ in range(N)]
    for i, (x, y) in enumerate(PAIRS):
        if (W[0][i], W[1][i]) == (th, tp):
            adj[x][y] = adj[y][x] = True
        elif (W[0][i], W[1][i]) != (m1, th):
            print(f"FAIL (1): the last box is not W at the pair {x},{y}")
            ok = False
    aut = automorphisms(adj)
    say(f"(1) the last box is W at theta = {theta}, top = {top}: {ok}; the graph has {sum(map(sum, adj)) // 2} edges, "
        f"degrees {sorted(sum(r) for r in adj)}, {len(aut)} automorphisms")
    for j, q in enumerate(Q):
        if j and not inside(Q[j - 1], q):
            print(f"FAIL (1): the box {a.boxes[j - 1]} is not contained in {a.boxes[j]}")
            ok = False
        for g in aut:
            if image(q, g) != q:
                print(f"FAIL (1): the box {a.boxes[j]} is not mapped to itself by the automorphism {g}")
                ok = False
                break
    say(f"    {len(Q)} nested boxes, each mapped to itself by every automorphism: {ok}")

    # ---- all images of the cells of the list
    imgs = []                                              # (file, automorphism index, box)
    for f in a.cells:
        seen = set()
        for gi, g in enumerate(aut):
            im = image(B[f], g)
            key = (tuple(im[0]), tuple(im[1]))
            if key not in seen:
                seen.add(key)
                imgs.append((f, gi, im))
    say(f"    {len(a.cells)} cells in the list, {len(imgs)} different images")
    used = {}

    budget = [200000]

    def covered(A):
        """Is the box A contained in the union of the images?  If one image contains it: yes.  Otherwise take an image
        that overlaps A and fails to contain it in as few pairs as possible; the part of A inside that image is
        covered, and what is left of A is at most two boxes for each such pair (below and above the image's interval),
        which are tested in the same way.  So a cell may be replaced by any subdivision of it."""
        for f, gi, im in imgs:
            if inside(A, im):
                used[f] = used.get(f, 0) + 1
                return True
        budget[0] -= 1
        if budget[0] < 0:
            return False
        npairs = len(PAIRS)
        best, bestk, bestf = None, None, None
        for f, gi, im in imgs:
            k = 0
            for i in range(npairs):
                if im[0][i] <= A[0][i] and A[1][i] <= im[1][i]:
                    continue
                lo, hi = max(A[0][i], im[0][i]), min(A[1][i], im[1][i])
                if lo >= hi:                              # no overlap of positive length in this pair
                    k = -1
                    break
                k += 1
                if bestk is not None and k >= bestk:
                    k = -1
                    break
            if k > 0:
                best, bestk, bestf = im, k, f
                if k == 1:
                    break
        if best is None:
            return False
        used[bestf] = used.get(bestf, 0) + 1
        lo, hi = list(A[0]), list(A[1])
        for i in range(npairs):
            if best[0][i] > lo[i]:
                h2 = list(hi)
                h2[i] = best[0][i]
                if not covered((list(lo), h2)):
                    return False
                lo[i] = best[0][i]
            if best[1][i] < hi[i]:
                l2 = list(lo)
                l2[i] = best[1][i]
                if not covered((l2, list(hi))):
                    return False
                hi[i] = best[1][i]
        return True

    def find(A, what):
        if covered(A):
            return True
        print(f"FAIL: no cell contains the box {what}" + (" (gave up: too many parts)" if budget[0] < 0 else ""))
        return False

    # ---- (2) layers
    for j in range(1, len(Q)):
        n = 0
        for i, (x, y) in enumerate(PAIRS):
            for side in ("lo", "hi"):
                lo, hi = list(Q[j][0]), list(Q[j][1])
                if side == "hi":
                    if Q[j][1][i] <= Q[j - 1][1][i]:
                        continue
                    lo[i] = Q[j - 1][1][i]
                else:
                    if Q[j][0][i] >= Q[j - 1][0][i]:
                        continue
                    hi[i] = Q[j - 1][0][i]
                n += 1
                if not find((lo, hi), f"A(layer {j}: {a.boxes[j - 1]} -> {a.boxes[j]}, pair {x},{y}, side {side}) "
                                      f"= [{F(lo[i], den)}, {F(hi[i], den)}] at that pair"):
                    ok = False
        say(f"(2) layer {j} ({a.boxes[j - 1].split('/')[-1]} -> {a.boxes[j].split('/')[-1]}): {n} boxes A(j, p, side)")

    # ---- (3) the core
    Q0, NP = Q[0], B[a.near]
    nimg = []
    for g in aut:
        im = image(NP, g)
        if im not in nimg:
            nimg.append(im)
    if len(nimg) != 2:
        print(f"FAIL (3): the near cell has {len(nimg)} images under the automorphisms, expected 2")
        return 1
    NM = nimg[1] if nimg[0] == NP else nimg[0]

    def cuts(C, name):
        """For every pair: None (C contains the interval of Q0), or the box-ends of Q0 beyond (or at) the cut of C."""
        out, good = {}, True
        for i, (x, y) in enumerate(PAIRS):
            below, above = C[0][i] > Q0[0][i], C[1][i] < Q0[1][i]
            if below and above:
                print(f"FAIL (3): {name} cuts the pair {x},{y} from both sides")
                good = False
            elif below:
                out[i] = (Q0[0][i], C[0][i])                # the part of Q0 below the lower end of C (closed)
            elif above:
                out[i] = (C[1][i], Q0[1][i])
        return out, good
    cp, g1 = cuts(NP, "N+")
    cm, g2 = cuts(NM, "N-")
    ok = ok and g1 and g2
    if set(cp) != set(cm):
        print("FAIL (3): N+ and N- cut different pairs")
        ok = False
    say(f"(3) the near cell cuts {len(cp)} pairs (the swapped pairs); its images are 2 boxes")
    for i in cp:
        lo1, hi1 = cp[i]
        lo2, hi2 = cm[i]
        if max(lo1, lo2) < min(hi1, hi2):                 # an open set of values beyond both cuts
            print(f"FAIL (3): the pair {PAIRS[i]} can be beyond the cut of N+ and of N- at once")
            ok = False
    n = 0
    for i in cp:
        for k in cm:
            if i == k:
                continue
            lo, hi = list(Q0[0]), list(Q0[1])
            lo[i], hi[i] = cp[i]
            lo[k], hi[k] = cm[k]
            n += 1
            if not find((lo, hi), f"V(p = {PAIRS[i]} beyond the cut of N+, q = {PAIRS[k]} beyond the cut of N-)"):
                ok = False
    say(f"    {n} boxes V(p, q)")
    unused = [f for f in a.cells if f not in used]
    say(f"cells of the list that were needed: {len(used)}; not needed: {len(unused)}")
    for f in unused:
        say(f"    not needed: {f}")
    print("COVER VERIFIED: W is contained in the union of the images of the near cell and of the cells of the list" if ok
          else "COVER NOT VERIFIED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
