#!/usr/bin/env python3
"""Reviewer's test 3 (sharp test on the penalized cells, independent of the author's spot16.py and of numpy).

    python3 rv_star.py CERT [CERT ...]

For every certificate whose added polynomials have the form -c (t - tau_ab)^2:
  1. a configuration is built from the centre tau (three points give a frame, the others are solved from their inner
     products with them), then moved to the nearby minimum of the energy by L-BFGS (floating point);
  2. its coordinates are taken as exact binary numbers, normalized with `decimal` at 60 digits, and
        value = sum_pairs ( (2 - 2t)^(-1/2) + extra_ab(t) )        (extra_ab exactly as the certificate states it)
     is computed with 60 digits, together with the distance of every inner product to the ends of its interval;
  3. the exact bound B of check16.py must not exceed the value.
The configuration is also written to out/star-labelled.json (labelling of the certificate).
"""
import decimal
import json
import math
import os
import sys
from decimal import Decimal as Dec
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import rv_opt                                                                 # noqa: E402
import check16                                                                # noqa: E402


def config_from_gram(G):
    """Points of R^3 whose Gram matrix is (nearly) G: a frame from three points that are far from collinear."""
    N = len(G)
    best = None
    for i in range(N):
        for j in range(i + 1, N):
            for k in range(j + 1, N):
                d = 1 + 2 * G[i][j] * G[i][k] * G[j][k] - G[i][j] ** 2 - G[i][k] ** 2 - G[j][k] ** 2
                if best is None or d > best[0]:
                    best = (d, i, j, k)
    _, i, j, k = best
    a = [1.0, 0.0, 0.0]
    b = [G[i][j], math.sqrt(1 - G[i][j] ** 2), 0.0]
    cx = G[i][k]
    cy = (G[j][k] - b[0] * cx) / b[1]
    c = [cx, cy, math.sqrt(max(0.0, 1 - cx * cx - cy * cy))]
    X = []
    for p in range(N):
        # solve <x, a> = G[i][p], <x, b> = G[j][p], <x, c> = G[k][p]
        x0 = G[i][p]
        x1 = (G[j][p] - b[0] * x0) / b[1]
        x2 = (G[k][p] - c[0] * x0 - c[1] * x1) / c[2]
        X.append([x0, x1, x2])
    return rv_lib.normalize(X)


def dec_value(X, ct, digits=60):
    decimal.getcontext().prec = digits
    D = lambda q: Dec(q.numerator) / Dec(q.denominator)
    P = [[D(Fraction(v)) for v in p] for p in X]
    nr = [sum(v * v for v in p).sqrt() for p in P]
    N = len(X)
    val = Dec(0)
    en = Dec(0)
    margin = None
    for i in range(N):
        for j in range(i + 1, N):
            t = sum(x * y for x, y in zip(P[i], P[j])) / (nr[i] * nr[j])
            pr = ct.pair[(i, j)]
            lo, hi = D(check16.as_fraction(pr["lo"])), D(check16.as_fraction(pr["hi"]))
            m = min(t - lo, hi - t)
            margin = m if margin is None else min(margin, m)
            f = 1 / (2 - 2 * t).sqrt()
            en += f
            val += f + sum(D(check16.as_fraction(e)) * t ** k for k, e in enumerate(pr["extra"]))
    return val, en, margin


def main():
    out = {}
    for path in sys.argv[1:]:
        obj = rv_lib.load_json(path)
        ct = check16.Cert(obj)
        assert ct.sizes == [1] * ct.N
        pen = check16.penalty_form(ct)
        if pen is None:
            print(f"{path}: not a penalized cell, skipped")
            continue
        # the centre, read here from the JSON object itself (not from the checker): extra = [-c tau^2, 2 c tau, -c]
        N = ct.N
        G = [[1.0] * N for _ in range(N)]
        cs = set()
        for rec in obj["pairs"]:
            e0, e1, e2 = (Fraction(x) for x in rec["extra"])
            c = -e2
            tau = e1 / (2 * c)
            assert e0 == -c * tau * tau
            cs.add(c)
            G[rec["a"]][rec["b"]] = G[rec["b"]][rec["a"]] = float(tau)
        assert len(cs) == 1 and cs.pop() == check16.as_fraction(pen[0])
        X0 = config_from_gram(G)
        err0 = max(abs(rv_lib.dot(X0[i], X0[j]) - G[i][j]) for i in range(N) for j in range(N))
        cell = rv_opt.Cell(list(range(N)), {(i, j): (-2.0, 2.0, []) for i in range(N) for j in range(i + 1, N)}, 0.0)
        fun = cell.make_fun([0.0] * cell.M, [0.0] * cell.M, 1.0)
        y, f, gn, nit = rv_opt.lbfgs(fun, [v for p in X0 for v in p], maxit=4000, gtol=1e-13)
        X, _ = cell.unpack(y)
        X = [list(p) for p in X]
        err1 = max(abs(rv_lib.dot(X[i], X[j]) - G[i][j]) for i in range(N) for j in range(i + 1, N))
        B = check16.as_fraction(check16.verify(ct)["bound"])
        decimal.getcontext().prec = 60
        Bd = Dec(B.numerator) / Dec(B.denominator)
        for label, Z in (("configuration built from tau", X0), ("after minimizing the energy", X)):
            val, en, margin = dec_value(Z, ct)
            print(f"{os.path.basename(path)}: c = {check16.as_fraction(pen[0])}; {label}: energy {str(en)[:26]}, value {str(val)[:26]}, "
                  f"least distance to an end of an interval {float(margin):.4f}; B = {str(Bd)[:26]}; value - B = {float(val - Bd):+.4e}  "
                  f"{'ok' if val >= Bd and margin > 0 else 'FAILED: B EXCEEDS THE VALUE AT A CONFIGURATION OF THE CELL'}")
        print(f"    (Gram error of the built configuration {err0:.1e}; gradient after {nit} iterations {gn:.1e}; largest |Gram - tau| after minimizing {err1:.1e})")
        out[os.path.basename(path)] = X
    if out:
        json.dump(out, open(os.path.join(HERE, "out", "star-labelled.json"), "w"))


if __name__ == "__main__":
    main()
