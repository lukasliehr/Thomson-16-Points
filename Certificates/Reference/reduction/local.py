"""Small local and upper-bound checker. Standard library only, no input reports.
Run from any directory. --inner additionally replays the existing penalized certificate.
See PROOF.md for the chart estimates and how the checks are used.
"""

from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt, prod
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = "near-r-30-d120-b120-D6-c0030"
if not __debug__:
    raise RuntimeError("Run without -O")

# Fixed-point closed intervals with a common denominator. Round out on every product.
D = 10**38


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(a, b):
        b = interval(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        b = interval(b)
        p = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return I(min(p) // D, -((-max(p)) // D))

    __rmul__ = __mul__

    def inv(a):
        assert a.lo > 0
        return I(D * D // a.hi, -((-D * D) // a.lo))

    def sqrt(a):
        assert a.lo >= 0
        return I(isqrt(a.lo * D), 1 + isqrt(a.hi * D))

    def lt_abs(a, c):
        return max(-a.lo, a.hi) < c * D


def interval(x):
    if isinstance(x, I):
        return x
    assert isinstance(x, (int, Q))
    return I((x * D) // 1, -((-x * D) // 1))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def unit(v):
    v = list(map(interval, v))
    s = dot(v, v).sqrt().inv()
    return [s * a for a in v]


def points():
    u, v = Q("0.36818862454788703962"), Q("-0.26741635543370547561")
    signs = [s for s in product((1, -1), repeat=3) if prod(s) == 1]
    pts = [unit(s) for s in signs]
    w = [1, u, v]
    for _ in range(3):
        pts.extend(unit([x * y for x, y in zip(s, w)]) for s in signs)
        w = [w[-1], *w[:-1]]
    perm = [6, 14, 0, 1, 3, 4, 10, 9, 13, 5, 8, 11, 15, 7, 2, 12]
    assert sorted(perm) == list(range(16))
    return [pts[i] for i in perm]


N = 16
P = points()
U = Q("92.911655302545")
mu = Q(8, 25)
rho = Q(1, 100000)
pairs = list(combinations(range(N), 2))


def local():
    # Euclidean energy derivatives and sphere curvature correction.
    H = [[interval(0) for _ in range(48)] for _ in range(48)]
    F = [[interval(0) for _ in range(3)] for _ in range(N)]
    E = interval(0)
    for i, j in pairs:
        d = [x - y for x, y in zip(P[i], P[j])]
        r = dot(d, d).sqrt()
        assert r.lo > Q(82, 100) * D
        z = r.inv()
        z3 = z * z * z
        z5 = z3 * z * z
        E += z
        for a in range(3):
            F[i][a] -= d[a] * z3
            F[j][a] += d[a] * z3
            for b in range(3):
                h = 3 * d[a] * d[b] * z5 - int(a == b) * z3
                for m, n, s in ((i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)):
                    H[3 * m + a][3 * n + b] += s * h
    assert E.hi < U * D
    for i in range(N):
        normal = dot(P[i], F[i])
        for a in range(3):
            assert (F[i][a] - normal * P[i][a]).lt_abs(Q(1, 10**16))
            for b in range(3):
                H[3 * i + a][3 * i + b] += 1024 * P[i][a] * P[i][b] - int(a == b) * (normal + mu)
    # Add the quadratic form |sum P_i x h_i|^2, which vanishes on the slice.
    for i, j in product(range(N), repeat=2):
        t = dot(P[i], P[j])
        for a, b in product(range(3), repeat=2):
            H[3 * i + a][3 * j + b] += int(a == b) * t - P[i][b] * P[j][a]
    # Interval Schur complements. No division by an interval containing zero.
    pivots = []
    for k in range(48):
        pivots.append(H[k][k].lo)
        s = H[k][k].inv()
        for i in range(k + 1, 48):
            f = H[i][k] * s
            for j in range(k + 1, i + 1):
                H[i][j] -= f * H[j][k]
    assert min(pivots) > 0
    # Operator norm estimates in the radius-rho chart ball (PROOF.md §2).
    s_min = Q(99, 100)
    assert 1 - rho**2 >= s_min**2
    assert 1 + rho / s_min <= Q(101, 100)
    assert 1 / s_min + rho**2 / s_min**3 <= 2
    assert 3 * rho / s_min**3 + 3 * rho**3 / s_min**5 <= 1
    assert 2 * Q(101, 100)**2 <= 2**2
    distance = Q(4, 5)
    assert Q(82, 100) - 4 * rho > distance
    assert 1 / distance**2 < 2 and 2 / distance**3 < 4 and 24 / distance**4 < 60
    per_pair = 60 * 2**3 + 3 * 4 * 2 * 2 + 2 * 2
    assert per_pair == 532
    assert mu - 15 * per_pair * rho == Q(1201, 5000) > Q(1, 5)
    assert 48 < 7**2
    assert 7 * Q(1, 10**16) < rho / 10
    print("PASS  E(P) < 92.911655302545, separation > 0.82, tangent gradient norm < 7e-16")
    print("PASS  48 positive pivots, Hessian on the slice > 8/25 at zero, > 1/5 throughout radius 1e-5")


def inner():
    # Import the actual proof checker, never rely on the status of an old report.
    sys.path.insert(0, str(ROOT / "exact"))
    import check16 as ck

    ck.use_gmpy2()
    with gzip.open(ROOT / "exact" / "certs" / (NAME + ".cert.json.gz")) as f:
        ct = ck.Cert(json.load(f))
    assert ct.sizes == [1] * 16
    ck.compare_cfg(ct, str(ROOT / "cfg" / (NAME + ".json")))
    c, tau = ck.penalty_form(ct)
    B = ck.as_fraction(ck.verify(ct)["bound"])
    assert B > Q("92.91165530254478") and ck.as_fraction(c) == Q(3, 1000)
    assert set(tau) == set(pairs)
    for i, j in pairs:
        t = dot(P[i], P[j])
        assert (t - ck.as_fraction(tau[i, j])).lt_abs(Q(1, 10**12))
        a = ct.pair[i, j]
        assert ck.as_fraction(a["lo"]) * D < t.lo <= t.hi < ck.as_fraction(a["hi"]) * D
        assert min(t.lo - ck.as_fraction(a["lo"]) * D, ck.as_fraction(a["hi"]) * D - t.hi) > D // 100
    assert U > B and (U - B) / Q(3, 1000) < Q(86, 10**7) ** 2
    assert Q(86, 10**7) + 11 * Q(1, 10**12) < rho
    print("PASS  N+ penalty, B > 92.91165530254478, all 120 centres within 1e-12")
    print("PASS  off-diagonal Gram distance < 8.600011e-6, sufficient for the chart")


if __name__ == "__main__":
    local()
    if sys.argv[1:] == ["--inner"]:
        inner()
    elif sys.argv[1:]:
        raise SystemExit("usage: local.py [--inner]")
