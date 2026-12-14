"""Stationarity separation check by harmonic completion, exact integers."""

from fractions import Fraction as F
from math import comb, factorial, lcm, isqrt
from pathlib import Path
import json

# Adapted from the sibling N15/reduction/analytic/check_sep.py.
import univariate as sep

U = F(92911655303, 10**9)
T = F(717, 1000)
TOP = F(19, 25)
END = F(69282, 100000)


def check(ok, why):
    if not ok:
        raise ValueError(why)


class P(dict):
    """Sparse polynomials in the two chord lengths and the inner product."""

    def __init__(self, a):
        super().__init__(a if isinstance(a, dict) else {(0, 0, 0): F(a)})

    def __add__(a, b):
        c = P(a)
        for k, v in P(b).items():
            c[k] = c.get(k, 0) + v
            if c[k] == 0:
                del c[k]
        return c

    def __mul__(a, b):
        if not isinstance(b, P):
            return P({k: v * b for k, v in a.items()})
        c = P({})
        for (i, j, k), v in a.items():
            for (p, q, r), w in b.items():
                key = (i + p, j + q, k + r)
                c[key] = c.get(key, 0) + v * w
        return P({k: v for k, v in c.items() if v})

    __radd__ = __add__
    __rmul__ = __mul__

    def __sub__(a, b):
        return a + (-1 * b)

    def __rsub__(a, b):
        return b + (-1 * a)


def powers(z, n):
    out = [P(1)]
    for _ in range(n):
        out.append(out[-1] * z)
    return out


def polynomial(cert, T=T):
    h = cert["h"]
    c = cert["c"]
    d = len(h) - 1
    check(c >= F(-1, 2) and all(k >= 0 for k in h[1:]), "signs")
    leg = sep.legendre(d)
    f = [F(0)]
    for a, m in zip(h, leg):
        f = sep.padd(f, [a * v for v in m])
    q = sep.padd([F(1)], [F(0)] + [-v for v in sep.compose(f, [1, 0, F(-1, 2)])])
    good, pieces, _, _ = sep.prove_nonneg(q, F(0), F(2), False)
    check(good, "univariate minorant")
    print(f"Degree {d} minorant, {pieces} pieces.", flush=True)

    r = P({(1, 0, 0): F(1)})
    s = P({(0, 1, 0): F(1)})
    t = P({(0, 0, 1): F(1)})
    a = 1 - F(1, 2) * r * r
    b = 1 - F(1, 2) * s * s
    A = powers(F(1, 2) * (a + b), d)
    B = powers(F(1, 2) * (a - b), d)
    p = powers(F(1, 2) * (1 + t), d)
    q = powers(F(1, 2) * (1 - t), d)
    D = powers(p[1] * q[1] - q[1] * A[2] - p[1] * B[2], d // 2)

    # Real part of [sqrt(p q) (v+iw)]^m.
    angle = {}
    for m in range(0, d + 1, 2):
        angle[m] = sum(
            (-1) ** k * comb(m, 2 * k) * B[m - 2 * k] * p[m // 2 - k] * D[k] for k in range(m // 2 + 1)
        )
    L = P(0)
    cost = P(0)
    for lm, w in cert["ws"].items():
        l, m = map(int, lm.split(","))
        check(
            lm == f"{l},{m}" and 1 <= l <= d and 0 <= m <= l and m % 2 == 0 and h[l] > 0,
            "mode",
        )
        deriv = sum(
            leg[l][i] * F(factorial(i), factorial(i - m)) * A[i - m] * p[(l - i) // 2]
            for i in range(m, l + 1)
            if leg[l][i] != 0
        )
        L += w * deriv * angle[m]
        norm = F(factorial(l + m), (1 + (m > 0)) * factorial(l - m))
        cost += w * w * norm / (2 * h[l]) * p[l] * q[m]

    # Degree three lower Taylor polynomial of (2-2t)^(-1/2) for T <= t <= TOP.
    scale = 10**14
    f0 = F(isqrt(int(scale**2 / (2 - 2 * T))), scale)
    z = powers((t - T) * F(1, 1 - T), 3)
    lower = f0 * sum(F(comb(2 * k, k), 4**k) * z[k] for k in range(len(z)))
    base = (1 + c * (1 + t)) * lower + 91 * h[0] - F(14, 2) * sum(h[1:]) - U - cost
    R = r * r * r
    S = s * s * s
    return R * S * (base + 14 * L) + 14 * (r * r * S + s * s * R + c * ((b - t * a) * S + (a - t * b) * R))


def bernmatrix(n, lo, hi):
    """Rows convert monomials to Bernstein coefficients, scaled by a positive integer."""
    den = lcm(lo.denominator, hi.denominator)
    a = int(den * lo)
    b = int(den * (hi - lo))
    d = factorial(n)
    return [
        [
            den ** (n - j)
            * sum(
                comb(j, k) * a ** (j - k) * b**k * comb(i, k) * (d // comb(n, k))
                for k in range(1 + min(i, j))
            )
            for j in range(n + 1)
        ]
        for i in range(n + 1)
    ]


def layers(poly, T=T, TOP=TOP, lo=END, lo2=END):
    n, m, d = [max(e[k] for e in poly) for k in range(3)]
    check(n == m and 0 < lo <= 2 and 0 < lo2 <= 2, "chord box")
    l = lcm(*(x.denominator for x in poly.values()))
    q = [[[0] * (n + 1) for _ in range(n + 1)] for _ in range(d + 1)]
    for (i, j, k), v in poly.items():
        q[k][i][j] = v.numerator * (l // v.denominator)
    x = bernmatrix(n, lo, F(2))
    y = bernmatrix(n, lo2, F(2))
    t = bernmatrix(d, T, TOP)

    def transform(A, M):
        return [[sum(a * b for a, b in zip(row, col) if a and b) for row in M] for col in zip(*A)]

    q = [transform(transform(a, x), y) for a in q]
    for row in t:
        yield [[sum(q[k][i][j] * a for k, a in enumerate(row)) for j in range(n + 1)] for i in range(n + 1)]


def split(row):
    """Both half intervals, with a common power of two applied."""
    n = len(row)
    u, v = [], []
    for k in range(n):
        u.append(row[0] << (n - 1 - k))
        v.append(row[-1] << (n - 1 - k))
        row = [a + b for a, b in zip(row, row[1:])]
    return u, v[::-1]


def verify(q, depth=0):
    if all(min(r) > 0 for r in q):
        return 1
    check(depth < 40 and min(q[0][0], q[-1][0], q[0][-1], q[-1][-1]) > 0, "unproved layer")
    a, b = zip(*(split(row) for row in zip(*q)))
    return verify(a, depth + 1) + verify(b, depth + 1)


def main():
    data = json.loads(Path(__file__).with_name("separation.json").read_text(), parse_float=F)
    check(data["t"] == T and END**2 <= 2 - 2 * TOP, "range")
    poly = polynomial(data)
    nums = [verify(a) for a in layers(poly)]
    print(f"Checked {len(nums)} Bernstein layers and {sum(nums)} rectangles.")
    print(f"All stationary configurations of 16 points with energy at most {U} have pair dots below {T}.")


if __name__ == "__main__":
    main()
