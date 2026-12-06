#!/usr/bin/env python3
"""Reviewer's side study: is the cell of a certificate non-empty?  Minimizes the sum of the squared violations of the
intervals alone (no energy) from random starts, for the labelled points only (classes of size 1) or for all points.

    python3 rv_feas.py CERT [STARTS=200] [SEED=1] [all]
"""
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rv_lib                                                                 # noqa: E402
import rv_opt                                                                 # noqa: E402


def main():
    obj = rv_lib.load_json(sys.argv[1])
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    allp = len(sys.argv) > 4
    full = rv_opt.cell_from_cert(obj, shrink=0.0)
    sizes = obj["class_sizes"]
    keep = [i for i, c in enumerate(full.cls) if allp or sizes[c] == 1]
    N = len(keep)
    idx = [(i, j) for i in range(N) for j in range(i + 1, N)]
    pos = {p: m for m, p in enumerate(full.idx)}
    lo = [full.lo0[pos[(keep[i], keep[j])]] for i, j in idx]
    hi = [full.hi0[pos[(keep[i], keep[j])]] for i, j in idx]

    def fun(y):
        X = []
        nr = []
        for i in range(N):
            a, b, c = y[3 * i:3 * i + 3]
            n = math.sqrt(a * a + b * b + c * c)
            nr.append(n)
            X.append((a / n, b / n, c / n))
        gx = [[0.0] * 3 for _ in range(N)]
        val = 0.0
        for m, (i, j) in enumerate(idx):
            t = sum(p * q for p, q in zip(X[i], X[j]))
            d = 0.0
            if t < lo[m]:
                d = t - lo[m]
            elif t > hi[m]:
                d = t - hi[m]
            if d:
                val += 0.5 * d * d
                for q in range(3):
                    gx[i][q] += d * X[j][q]
                    gx[j][q] += d * X[i][q]
        g = []
        for i in range(N):
            r = sum(p * q for p, q in zip(gx[i], X[i]))
            g.extend((gx[i][q] - r * X[i][q]) / nr[i] for q in range(3))
        return val, g

    best = None
    hist = []
    for s in range(starts):
        y, f, gn, nit = rv_opt.lbfgs(fun, [v for p in rv_opt.random_points(N, rng) for v in p], maxit=2000, gtol=1e-13)
        X = [y[3 * i:3 * i + 3] for i in range(N)]
        X = rv_lib.normalize(X)
        worst = 0.0
        for m, (i, j) in enumerate(idx):
            t = rv_lib.dot(X[i], X[j])
            worst = max(worst, lo[m] - t, t - hi[m])
        hist.append(worst)
        if best is None or worst < best[0]:
            best = (worst, f, X)
    hist.sort()
    print(f"{os.path.basename(sys.argv[1])}: {N} points ({'all' if allp else 'classes of size 1 only'}), {starts} random starts: "
          f"least maximal violation of an interval {best[0]:.3e} (sum of squares {2 * best[1]:.3e}); "
          f"starts with violation below 1e-9: {sum(1 for h in hist if h < 1e-9)}; smallest five: {[f'{h:.2e}' for h in hist[:5]]}")
    worst, f, X = best
    print("   pairs of the best configuration that are outside or at an end of their interval (inner product, interval, violation):")
    for m, (i, j) in enumerate(idx):
        t = rv_lib.dot(X[i], X[j])
        if t < lo[m] + 1e-6 or t > hi[m] - 1e-6:
            print(f"     points {keep[i]}, {keep[j]}: t = {t:+.5f}, interval [{lo[m]:+.4f}, {hi[m]:+.4f}], violation {max(lo[m] - t, t - hi[m]):+.2e}")
    # the largest energy that any configuration of the cell could have: every pair at the upper end of its interval
    emax = sum(1.0 / math.sqrt(2 - 2 * h) for h in full.hi0)
    print(f"   (for comparison: no configuration of the cell has an energy above sum_pairs f(hi) = {emax:.4f})")
    return best


if __name__ == "__main__":
    main()
