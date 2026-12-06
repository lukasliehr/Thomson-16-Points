#!/usr/bin/env python3
"""Reviewer's test 9 (exact): the conclusion of step (d) for real certificates.  For every pair type the checker's K_ab
(check16.pair_poly) and eps_ab (check16.minorant_loss) are taken, and  K_ab(t) - eps_ab <= (2 - 2t)^(-1/2)  is tested in
exact rational arithmetic at 257 points of [lo, hi], both ends included (d <= 0 or d^2 (2 - 2t) <= 1).
Also printed: how much the test would fail without eps (the least of f - K over the points, in floating point).

    python3 rv_minorant.py CERT [CERT ...]
"""
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402

bad = 0
for path in sys.argv[1:]:
    ct = check16.Cert(rv_lib.load_json(path))
    viol = 0
    least = float("inf")
    least_noeps = float("inf")
    for (a, b) in ct.edges:
        pr = ct.pair[(a, b)]
        K = [check16.as_fraction(c) for c in check16.pair_poly(ct, a, b)]
        eps, rmin = check16.minorant_loss(ct, a, b, K)
        eps = check16.as_fraction(eps)
        lo, hi = check16.as_fraction(pr["lo"]), check16.as_fraction(pr["hi"])
        for g in range(257):
            t = lo + (hi - lo) * Fr(g, 256)
            x = (2 * t - lo - hi) / (hi - lo)
            Kv = Fr(0)
            for c in reversed(K):
                Kv = Kv * x + c
            d = Kv - eps
            if d > 0 and d * d * (2 - 2 * t) > 1:
                viol += 1
            f = 1 / math.sqrt(float(2 - 2 * t))
            least = min(least, f - float(d))
            least_noeps = min(least_noeps, f - float(Kv))
    bad += viol > 0
    print(f"{os.path.basename(path)}: {len(ct.edges)} pair types x 257 points: violations of K - eps <= f: {viol}; "
          f"least f - K + eps = {least:+.3e}; least f - K = {least_noeps:+.3e}  {'ok' if not viol else 'FAILED'}", flush=True)
sys.exit(1 if bad else 0)
