#!/usr/bin/env python3
"""Reviewer's test 10: can a KNOWN low-energy configuration be labelled so that it lies in a cell whose certified bound
is above its energy?  (If yes: a soundness bug, with an explicit configuration.)

    python3 rv_labelfit.py CONFIGS.json CERT [CERT ...]

CONFIGS.json: {name: list of 16 unit vectors}.  For every certificate the cell is read, the bound B is computed with
check16.py, and for every configuration ALL assignments of its points to the points of the cell (classes of several
points: any subset) are searched by backtracking for one with every inner product inside its interval.  The search is
exhaustive; inner products closer than 1e-9 to an end of an interval count as inside (so "no labelling" is safe).
Mirror images have the same inner products and need no separate search.
"""
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402


def fits(G, cls, lo, hi, limit=3):
    """All (up to `limit`) injective maps  cell point -> configuration point  with every pair inside its interval.  Returns
    (list of maps, number of nodes of the search)."""
    N = len(cls)
    found = []
    nodes = 0
    # order of the cell points: most constrained first (narrowest intervals to the points already placed)
    width = [sum(hi[i][j] - lo[i][j] for j in range(N) if j != i) for i in range(N)]
    order = sorted(range(N), key=lambda i: width[i])
    assign = {}
    used = [False] * N

    def rec(depth):
        nonlocal nodes
        if len(found) >= limit:
            return
        if depth == N:
            found.append(dict(assign))
            return
        i = order[depth]
        for p in range(N):
            if used[p]:
                continue
            ok = True
            for j, q in assign.items():
                t = G[p][q]
                if t < lo[i][j] - 1e-9 or t > hi[i][j] + 1e-9:
                    ok = False
                    break
            if ok:
                nodes += 1
                assign[i] = p
                used[p] = True
                rec(depth + 1)
                del assign[i]
                used[p] = False

    rec(0)
    return found, nodes


def main():
    configs = json.load(open(sys.argv[1]))
    bad = 0
    for path in sys.argv[2:]:
        obj = rv_lib.load_json(path)
        sizes = obj["class_sizes"]
        cls = [a for a, n in enumerate(sizes) for _ in range(n)]
        N = len(cls)
        pr = {(p["a"], p["b"]): (float(Fraction(p["lo"])), float(Fraction(p["hi"])), [float(Fraction(x)) for x in p.get("extra", [])])
              for p in obj["pairs"]}
        lo = [[0.0] * N for _ in range(N)]
        hi = [[0.0] * N for _ in range(N)]
        for i in range(N):
            for j in range(N):
                if i != j:
                    a, b = sorted((cls[i], cls[j]))
                    lo[i][j], hi[i][j] = pr[(a, b)][0], pr[(a, b)][1]
        B = float(check16.as_fraction(check16.verify(check16.Cert(obj))["bound"]))
        for name, X in configs.items():
            G = rv_lib.gram(X)
            E = rv_lib.energy(X)
            found, nodes = fits(G, cls, lo, hi)
            if found:
                m = found[0]
                Y = [X[m[i]] for i in range(N)]
                val = 0.0
                for i in range(N):
                    for j in range(i + 1, N):
                        t = rv_lib.dot(Y[i], Y[j])
                        a, b = sorted((cls[i], cls[j]))
                        val += 1.0 / (2 - 2 * t) ** 0.5 + sum(e * t ** k for k, e in enumerate(pr[(a, b)][2]))
                verdict = "ok (the value is not below B)" if val >= B - 2e-13 else "SOUNDNESS BUG: A CONFIGURATION OF THE CELL BELOW THE BOUND"
                bad += val < B - 2e-13
                print(f"{os.path.basename(path)}: B = {B:.12f}; configuration {name} (energy {E:.12f}): {len(found)}{'+' if len(found) >= 3 else ''} "
                      f"labelling(s) inside the cell ({nodes} nodes); value there {val:.12f}, value - B = {val - B:+.3e}  {verdict}", flush=True)
            else:
                print(f"{os.path.basename(path)}: B = {B:.12f}; configuration {name} (energy {E:.12f}): no labelling lies in the cell "
                      f"(exhaustive, {nodes} nodes)  {'ok' if True else ''}", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
