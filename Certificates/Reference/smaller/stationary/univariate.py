"""Legendre and Bernstein arithmetic, from N15/camp/exact/base/sepcheck15.py."""

from fractions import Fraction as F
from math import comb


def legendre(d):
    """Coefficient lists (lowest power first) of P_0, ..., P_d, exact."""
    P = [[F(1)], [F(0), F(1)]]
    for k in range(2, d + 1):
        a = [F(0)] + [F(2 * k - 1, k) * c for c in P[k - 1]]
        b = [F(k - 1, k) * c for c in P[k - 2]] + [F(0), F(0)]
        P.append([a[i] - b[i] for i in range(k + 1)])
    return P[: d + 1]


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(n)]


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def compose(p, g):
    """p(g(u)) by Horner."""
    out = [F(0)]
    for c in reversed(p):
        out = padd(pmul(out, g), [c])
    return out


def peval(p, x):
    v = F(0)
    for c in reversed(p):
        v = v * x + c
    return v


def bernstein(p, a, b):
    """Bernstein coefficients of p on [a, b]."""
    n = len(p) - 1
    # p(a + (b - a) x) in powers of x
    q = compose(p, [a, b - a])
    q = q + [F(0)] * (n + 1 - len(q))
    return [sum(F(comb(i, j), comb(n, j)) * q[j] for j in range(i + 1)) for i in range(n + 1)]


def split(bc):
    """de Casteljau at 1/2: Bernstein coefficients on the two halves."""
    left, right = [], []
    cur = list(bc)
    while cur:
        left.append(cur[0])
        right.append(cur[-1])
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
    return left, right[::-1]


def prove_nonneg(p, a, b, strict, maxdepth=40):
    """True if p >= 0 on [a, b] (strict: p > 0 on (a, b], and the left end may be a zero only of the form allowed by
    the caller: here p(a) > 0 is required as well) is proved by subdivision; also returns (pieces, depth, least
    coefficient seen on an accepted piece)."""
    stack = [(bernstein(p, a, b), 0)]
    pieces, deep, least = 0, 0, None
    while stack:
        bc, dep = stack.pop()
        m = min(bc)
        if (m > 0) if strict else (m >= 0):
            pieces += 1
            deep = max(deep, dep)
            least = m if least is None or m < least else least
            continue
        if bc[0] < 0 or bc[-1] < 0 or (strict and (bc[0] <= 0 or bc[-1] <= 0)):
            return False, pieces, dep, m  # a value at an end point of a piece violates the claim
        if dep >= maxdepth:
            return False, pieces, dep, m
        l, r = split(bc)
        stack.append((l, dep + 1))
        stack.append((r, dep + 1))
    return True, pieces, deep, least
