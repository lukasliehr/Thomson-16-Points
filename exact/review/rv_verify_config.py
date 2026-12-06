#!/usr/bin/env python3
"""Reviewer's tool: is a stored configuration a configuration of the cell of a certificate, and what is its value?

    python3 rv_verify_config.py CERT CONFIG.json[:KEY] [--mk FILE.mk.json]

The coordinates are taken as exact binary numbers p_i; the configuration is x_i = p_i / |p_i|.  Membership in the cell is
decided in exact rational arithmetic (lo <= <p_i,p_j> / (|p_i| |p_j|) <= hi by comparing squares with the right signs),
the value  sum f + extra  with `decimal` at 50 digits.  The exact bound B comes from check16.py.  With --mk the
floating-point bound of the solver recorded at the creation of the certificate is printed next to it.
"""
import decimal
import json
import os
import sys
from decimal import Decimal as Dec
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402

decimal.getcontext().prec = 50


def cmp_t(dotv, n2i, n2j, bound):
    """sign of  dot / sqrt(n2i n2j) - bound  for rationals (exact)."""
    # compare dot with bound * sqrt(n2i n2j)
    rhs2 = bound * bound * n2i * n2j
    if bound >= 0:
        if dotv < 0:
            return -1
        d = dotv * dotv - rhs2
    else:
        if dotv >= 0:
            return 1
        d = rhs2 - dotv * dotv
    return (d > 0) - (d < 0)


def main():
    cert = sys.argv[1]
    path, _, key = sys.argv[2].partition(":")
    X = json.load(open(path))
    X = X[key] if key else X
    if isinstance(X, dict):
        X = X["X"]
    obj = rv_lib.load_json(cert)
    sizes = obj["class_sizes"]
    cls = [a for a, n in enumerate(sizes) for _ in range(n)]
    pr = {(p["a"], p["b"]): p for p in obj["pairs"]}
    P = [[Fr(v) for v in p] for p in X]
    n2 = [sum(v * v for v in p) for p in P]
    N = len(P)
    inside = True
    D = lambda q: Dec(q.numerator) / Dec(q.denominator)
    val = Dec(0)
    en = Dec(0)
    margin = None
    for i in range(N):
        for j in range(i + 1, N):
            a, b = sorted((cls[i], cls[j]))
            p = pr[(a, b)]
            lo, hi = Fr(p["lo"]), Fr(p["hi"])
            dotv = sum(x * y for x, y in zip(P[i], P[j]))
            inside &= cmp_t(dotv, n2[i], n2[j], lo) >= 0 and cmp_t(dotv, n2[i], n2[j], hi) <= 0
            t = D(dotv) / (D(n2[i]) * D(n2[j])).sqrt()
            m = min(t - D(lo), D(hi) - t)
            margin = m if margin is None else min(margin, m)
            f = 1 / (2 - 2 * t).sqrt()
            en += f
            val += f + sum(D(Fr(e)) * t ** k for k, e in enumerate(p.get("extra", [])))
    B = check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])
    Bd = D(B)
    line = (f"{os.path.basename(cert)}: configuration of the cell (exact test): {inside}; least distance to an end of an interval {float(margin):.3e}; "
            f"energy {str(en)[:22]}; value {str(val)[:22]}; exact B {str(Bd)[:22]}; value - B = {float(val - Bd):+.6e}")
    if "--mk" in sys.argv:
        mk = json.load(open(sys.argv[sys.argv.index("--mk") + 1]))
        fb = Dec(repr(mk["float_bound"]))
        line += f"; solver's floating-point bound {mk['float_bound']:.12f}, value - (floating-point bound) = {float(val - fb):+.6e}"
    ok = inside and val >= Bd
    print(line + ("   ok" if ok else "   B EXCEEDS THE VALUE AT A CONFIGURATION OF THE CELL" if inside else "   (not in the cell)"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
