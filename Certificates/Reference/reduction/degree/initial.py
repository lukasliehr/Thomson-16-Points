"""A short unconditional separation bound from the Legendre addition formula."""

from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O")


def plus(a, b):
    v = [Q(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            v[i] += x
    return v


def times(a, b):
    v = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return v


def verify(p, u, v):
    # Bernstein coefficients of p on [u,v].
    g = [Q(0)]
    for x in reversed(p):
        g = plus(times(g, [u, v - u]), [x])
    n = len(p) - 1
    assert g[-1] == 0
    b = [sum(g[j] * comb(i, j) / comb(n, j) for j in range(i + 1)) for i in range(n + 1)]

    def test(b, depth):
        if min(b) >= 0:
            return 1
        assert depth > 0
        L = []
        R = []
        while b:
            L.append(b[0])
            R.append(b[-1])
            b = [(s + t) / 2 for s, t in zip(b, b[1:])]
        return test(L, depth - 1) + test(R[::-1], depth - 1)

    return test(b, 20)


def initial():
    c = [
        Q(i, 10**8)
        for i in [
            85848174,
            59230492,
            36411148,
            19735516,
            8340088,
            2728312,
            0,
            0,
            0,
            512188,
            259037,
            241884,
            0,
            0,
            0,
            0,
            18946,
        ]
    ]
    m = Q(9283889, 10**8)
    assert min(c) >= 0
    x = [Q(1), Q(0), Q(-1, 2)]
    L = [[Q(1)], x]
    for i in range(2, len(c)):
        L.append(plus(times([Q(2 * i - 1, i)], times(x, L[-1])), times([Q(1 - i, i)], L[-2])))
    p = [Q(1)]
    for a, l in zip(c, L):
        p = plus(p, times([Q(0), -a], l))
    # s^2<=2/5 implies s<=1265/2000.
    assert Q(1265, 2000) ** 2 > Q(2, 5)
    leaves = verify(p, 0, Q(2)) + verify(plus(p, [Q(0), -m]), 0, Q(1265, 2000))
    B = 120 * c[0] - 8 * sum(c[1:]) + m
    assert B > Q("92.911655303")
    print("PASS  cap 4/5, bound", B, "leaves", leaves)


if __name__ == "__main__":
    initial()
