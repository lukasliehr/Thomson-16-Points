"""A sharp test of soundness for the certificates of penalized cells (evidence, not part of a proof):
the certified bound B must not exceed the value of  E - c sum (t - tau)^2  at any configuration of the cell.

    python spot16.py CERT.json[.gz] [--digits 60] [--pure]

The program runs the checker on the certificate (exact B), builds a configuration whose Gram matrix is the centre tau of
the penalty (numpy: three largest eigenvalues; then the points are taken as exact binary numbers and normalized), tests
with `decimal` arithmetic of the given precision that it lies in the cell, and prints  value - B.  For a certificate that
attains the minimum (symcert.py --sharp) this difference is of the order 1e-13, so the test is very sensitive: a bound
that were too large by one part in 1e15 of the energy would be seen.
"""
import argparse
import decimal
import gzip
import json
import sys
from decimal import Decimal as Dec
from fractions import Fraction as Fr

import numpy as np

import check16


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--digits", type=int, default=60)
    ap.add_argument("--pure", action="store_true")
    a = ap.parse_args()
    if not a.pure:
        check16.use_gmpy2()
    raw = open(a.cert, "rb").read()
    ct = check16.Cert(json.loads(gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw))
    pen = check16.penalty_form(ct)
    if pen is None:
        raise SystemExit("spot16.py: the cell is not penalized, there is no centre to test")
    c, taus = pen
    B = check16.as_fraction(check16.verify(ct)["bound"])
    N = ct.N
    G0 = np.eye(N)
    for (i, j), tau in taus.items():
        G0[i, j] = G0[j, i] = float(check16.as_fraction(tau))
    w, V = np.linalg.eigh(G0)
    X = V[:, -3:] * np.sqrt(w[-3:])
    decimal.getcontext().prec = a.digits
    D = lambda q: Dec(q.numerator) / Dec(q.denominator)
    P = [[Dec(Fr(float(v)).numerator) / Dec(Fr(float(v)).denominator) for v in row] for row in X]      # exact binary coordinates
    nrm = [sum(v * v for v in p).sqrt() for p in P]
    val, inside, margin = Dec(0), True, None
    for i in range(N):
        for j in range(i + 1, N):
            t = sum(x * y for x, y in zip(P[i], P[j])) / (nrm[i] * nrm[j])
            pr = ct.pair[(i, j)]
            lo, hi = D(check16.as_fraction(pr["lo"])), D(check16.as_fraction(pr["hi"]))
            inside &= lo < t < hi
            margin = min(t - lo, hi - t) if margin is None else min(margin, t - lo, hi - t)
            val += (2 - 2 * t).sqrt() ** -1 + sum(D(check16.as_fraction(e)) * t ** k for k, e in enumerate(pr["extra"]))
    diff = val - D(B)
    print(f"{a.cert}: c = {check16.as_fraction(c)}; configuration with the Gram matrix tau (largest error {np.max(np.abs(X @ X.T - G0)):.1e}): "
          f"in the cell: {inside} (least distance to an end of an interval {float(margin):.4f})")
    print(f"   value of E - c sum (t - tau)^2 there   {str(val)[:32]}")
    print(f"   certified bound B                       {str(D(B))[:32]}")
    print(f"   value - B = {float(diff):+.6e}   {'ok: B does not exceed the value' if inside and diff >= 0 else 'FAILED'}")
    return 0 if inside and diff >= 0 else 1


if __name__ == "__main__":
    sys.exit(main())
