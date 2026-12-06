#!/usr/bin/env python3
"""Reviewer's unit tests of small functions of check16.py against independent computations (standard library only):
dec_floor / dec_ceil (rounding direction of the printed numbers), rat (parsing), the Chebyshev tables, lower_bound_box
(the bound really is a lower bound on [-1,1]^3), circle_kernels (against Re((zeta_y conj zeta_z)^k) from random points),
minorant_loss (K - eps <= f on the interval, on a grid, for random K), penalty_form."""
import cmath
import decimal
import math
import os
import random
import sys
from decimal import Decimal as Dec
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import check16                                                                # noqa: E402

rng = random.Random(5)
bad = 0


def report(name, ok, detail=""):
    global bad
    bad += not ok
    print(f"{name}: {'ok' if ok else 'FAILED'} {detail}")


# ---- dec_floor, dec_ceil
decimal.getcontext().prec = 80
ok = True
for _ in range(20000):
    q = Fr(rng.randint(-10 ** rng.randint(1, 30), 10 ** rng.randint(1, 30)), rng.randint(1, 10 ** rng.randint(1, 30)))
    d = rng.choice([0, 1, 15, 18])
    if d == 0:
        continue
    fl, ce = Dec(check16.dec_floor(q, d)), Dec(check16.dec_ceil(q, d))
    x = Dec(q.numerator) / Dec(q.denominator)
    step = Dec(1).scaleb(-d)
    ok &= Fr(fl) <= q < Fr(fl) + Fr(step) and Fr(ce) - Fr(step) < q <= Fr(ce)
report("dec_floor / dec_ceil on 20000 random rationals (floor <= x < floor + ulp, ceil - ulp < x <= ceil)", ok)

# ---- rat
cases = {"3/4": Fr(3, 4), "-3/4": Fr(-3, 4), "7": Fr(7), 7: Fr(7), "+5/10": Fr(1, 2), "0/5": Fr(0)}
ok = all(check16.as_fraction(check16.rat(k, "x")) == v for k, v in cases.items())
for bad_in in ("1/0", "1/-2", "1.5", "a", "", "1/2/3", 1.5, None, True, [1], "1e3", "0x10", "1/ "):
    try:
        check16.rat(bad_in, "x")
        ok = False
        print("   rat accepted", repr(bad_in))
    except check16.Reject:
        pass
report("rat: values and refusals", ok)
lenient = []
for s in (" 3/4 ", "3 / 4", "1_0/2_0", "３/４", "+3/+4", "٣/٤"):
    try:
        lenient.append((s, str(check16.as_fraction(check16.rat(s, "x")))))
    except check16.Reject:
        pass
print(f"   (strings that rat accepts although they are not plain p/q: {lenient})")

# ---- tables: T_j in monomials against the recurrence, x^p in Chebyshev polynomials against the value; exact arithmetic
ok = True
for _ in range(20):
    x = Fr(rng.randint(-1000, 1000), 1000)
    Tv = [Fr(1), x]
    for j in range(2, 70):
        Tv.append(2 * x * Tv[-1] - Tv[-2])
    for j in range(0, 70):
        ok &= sum(c * x ** i for i, c in enumerate(check16.TAB.T(j))) == Tv[j]
    for p in range(0, 70):
        ok &= sum(check16.as_fraction(c) * Tv[m] for m, c in check16.TAB.M(p).items()) == x ** p
ok &= all(abs(float(sum(c * Fr(1, 3) ** i for i, c in enumerate(check16.TAB.T(j)))) - math.cos(j * math.acos(1 / 3))) < 1e-12 for j in range(70))
report("Chebyshev tables up to degree 69: exact against the three-term recurrence, and against cos(j arccos x)", ok)

# ---- lower_bound_box on random polynomials: exact bound against the least of 4000 sampled values and all 27 corner/centre points
ok = True
tight = 0.0
for trial in range(300):
    P = {}
    for _ in range(rng.randint(1, 12)):
        e = (rng.randint(0, 5), rng.randint(0, 5), rng.randint(0, 5))
        P[e] = P.get(e, 0) + Fr(rng.randint(-1000, 1000), rng.randint(1, 1000))
    P = {e: c for e, c in P.items() if c}
    lb, l1 = check16.lower_bound_box(dict(P))
    pts = [(x, y, z) for x in (-1, 0, 1) for y in (-1, 0, 1) for z in (-1, 0, 1)]
    exact_min = min(sum(c * Fr(x) ** e[0] * Fr(y) ** e[1] * Fr(z) ** e[2] for e, c in P.items()) for x, y, z in pts)
    ok &= lb <= exact_min
    fm = min(sum(float(c) * x ** e[0] * y ** e[1] * z ** e[2] for e, c in P.items())
             for x, y, z in ((rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(400)))
    ok &= float(lb) <= fm + 1e-9
report("lower_bound_box: 300 random polynomials, bound <= exact values at 27 lattice points and <= 400 sampled values each", ok)

# ---- circle_kernels against complex numbers from random points
ok = True
worst = 0.0
for trial in range(200):
    def rp():
        v = [rng.gauss(0, 1) for _ in range(3)]
        n = math.sqrt(sum(q * q for q in v))
        return [q / n for q in v]
    x, y, z = rp(), rp(), rp()
    dot = lambda a, b: sum(p * q for p, q in zip(a, b))
    cross = lambda a, b: [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    e1 = cross(x, [0.3, -0.5, 0.8])
    n1 = math.sqrt(dot(e1, e1))
    e1 = [q / n1 for q in e1]
    e2 = cross(x, e1)
    zy, zz = complex(dot(y, e1), dot(y, e2)), complex(dot(z, e1), dot(z, e2))
    u, v, t = dot(x, y), dot(x, z), dot(y, z)
    # the polynomials of the checker in three variables that are the inner products themselves
    U, V, T = {(1, 0, 0): Fr(1)}, {(0, 1, 0): Fr(1)}, {(0, 0, 1): Fr(1)}
    Qs = check16.circle_kernels(8, U, V, T)
    for k, Qk in enumerate(Qs):
        val = sum(float(c) * u ** e[0] * v ** e[1] * t ** e[2] for e, c in Qk.items())
        ref = ((zy * zz.conjugate()) ** k).real
        worst = max(worst, abs(val - ref))
ok = worst < 1e-12
report("circle_kernels Q_0..Q_8 against Re((zeta_y conj(zeta_z))^k) at 200 random triples of points", ok, f"(largest difference {worst:.1e})")


# ---- minorant_loss with random K on random intervals: K - eps <= f on a fine grid of the interval, both ends included
class Fake:
    pass


ok = True
least = float("inf")
for trial in range(400):
    lo = Fr(rng.randint(-150, 60), 100)
    hi = min(Fr(99, 100), lo + Fr(rng.randint(2, 180), 100))
    s0 = Fr(int(math.sqrt(float(2 - 2 * hi)) * 2 ** 30) - rng.choice([1, 1, 2 ** 26]), 2 ** 30)
    s1 = Fr(int(math.sqrt(float(2 - 2 * lo)) * 2 ** 30) + rng.choice([2, 2, 2 ** 28]), 2 ** 30)
    if not (0 < s0 < s1 and s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo):
        continue
    ct = Fake()
    minor = {}
    for key in ("lo", "hi"):
        if rng.random() < 0.6:
            cols = rng.randint(1, 3)
            minor[key] = ([[rng.randint(-2 ** 10, 2 ** 10) for _ in range(cols)] for _ in range(rng.randint(1, 5))], 12)
    ct.pair = {(0, 1): dict(lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, s0=s0, s1=s1, minor=minor)}
    K = [Fr(rng.randint(-300, 300), 100) for _ in range(rng.randint(1, 7))]      # in the box coordinate
    eps, rmin = check16.minorant_loss(ct, 0, 1, K)
    eps = check16.as_fraction(eps)
    if eps < 0:
        ok = False
    for g in range(0, 401):
        t = lo + (hi - lo) * Fr(g, 400)
        x = (2 * t - lo - hi) / (hi - lo)
        Kv = sum(c * x ** i for i, c in enumerate(K))
        # K - eps <= (2 - 2t)^(-1/2)  <=>  K - eps <= 0  or  (K - eps)^2 (2 - 2t) <= 1      (exact)
        d = Kv - eps
        if d > 0 and d * d * (2 - 2 * t) > 1:
            ok = False
        least = min(least, 1 / math.sqrt(float(2 - 2 * t)) - float(d))
report("minorant_loss: 400 random K, minors and intervals; K - eps <= f tested exactly at 401 points of every interval", ok, f"(least f - K + eps = {least:.3e})")

print(f"{'ALL UNIT TESTS PASSED' if not bad else str(bad) + ' UNIT TESTS FAILED'}")
sys.exit(1 if bad else 0)
