"""Recompute the Hessian on a direct tangent basis by differentiating f(t).
Use Arb real balls instead of the archived fixed-point ambient calculation."""

from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
import gzip, json
from flint import arb, ctx, fmpq

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec = 540


def ball(n):
    v = Q(n)
    return arb(fmpq(v.numerator, v.denominator))


def dot(v, w):
    return sum(x * y for x, y in zip(v, w, strict=True))


def cross(x, y):
    return [x[(k + 1) % 3] * y[(k + 2) % 3] - x[(k + 2) % 3] * y[(k + 1) % 3] for k in range(3)]


def unit(x):
    norm = dot(x, x).sqrt()
    assert norm > 0
    return tuple(t / norm for t in x)


def orbit(u, v):
    # Explicit reference in the labeling used for the near cell.
    sgn = [x for x in product((1, -1), repeat=3) if prod(x) == 1]
    a = [unit(tuple(map(arb, s))) for s in sgn]
    u, v = ball(u), ball(v)
    for row in [(arb(1), u, v), (v, arb(1), u), (u, v, arb(1))]:
        a.extend(unit([x * y for x, y in zip(s, row)]) for s in sgn)
    return [a[i] for i in [6, 14, 0, 1, 3, 4, 10, 9, 13, 5, 8, 11, 15, 7, 2, 12]]


P = orbit("0.36818862454788703962", "-0.26741635543370547561")
Y = orbit(
    "0.36818862454788703962126019619784314975592514977297739071011646574207505324061310572382109661036779459678",
    "-0.2674163554337054756130251343356106884460583187486552772843984453201734644018604908898628911079543126881",
)
pairs = list(combinations(range(16), 2))


def energy_gradient(A):
    f = arb(0)
    g = [[arb(0) for _ in range(3)] for i in range(16)]
    for i, j in pairs:
        t = dot(A[i], A[j])
        r = (2 - 2 * t).sqrt()
        assert r > ball("0.82")
        f += 1 / r
        for u, v in [(i, j), (j, i)]:
            for k in range(3):
                g[u][k] += (A[v][k] - t * A[u][k]) / (r**3)
    return f, sum(dot(v, v) for v in g)


def hessian():
    h = []
    for p in P:
        x = unit(cross(p, [arb(1), arb(0), arb(0)]))
        y = unit(cross(p, x))
        h.extend([x, y])
    rot = [cross(P[i // 2], v) for i, v in enumerate(h)]
    s = [(2 - 2 * dot(P[i], P[j])).sqrt() for i, j in pairs]
    # The two normalized directions at every point are exactly orthogonal
    # mathematically. The rotation gauge is zero for all slice variations.
    H = [[dot(u, v) - int(i == j) * ball("0.32") for j, v in enumerate(rot)] for i, u in enumerate(rot)]
    for (i, j), r in zip(pairs, s):
        indices = [2 * i, 2 * i + 1, 2 * j, 2 * j + 1]
        grad = {k: dot(h[k], P[j if k // 2 == i else i]) for k in indices}
        t = dot(P[i], P[j])
        for a, b in product(indices, indices):
            # f''(t) dt dt + f'(t) d²t
            d2 = -t * int(a == b) if a // 2 == b // 2 else dot(h[a], h[b])
            H[a][b] += 3 * grad[a] * grad[b] / (r**5) + d2 / (r**3)
    # Certify Cholesky without pivoting.
    L = [[arb(0) for _ in range(32)] for _ in range(32)]
    for i in range(32):
        for j in range(i + 1):
            v = H[i][j] - dot(L[i][:j], L[j][:j])
            if i == j:
                assert v > 0
                L[i][j] = v.sqrt()
            else:
                L[i][j] = v / L[j][j]
    print("PASS  32 tangent Cholesky pivots, slice lower bound 8/25")
    # Exact upper bounds on derivatives of the scalar chart and the pair potential.
    radius = Q(1, 10**5)
    assert Q(82, 100) - 4 * radius > Q(4, 5)
    assert Q(24) / (Q(4, 5) ** 4) < 60
    assert Q(2) / (Q(4, 5) ** 3) < 4
    assert 60 * 8 + 3 * 4 * 4 + 2 * 2 == 532
    assert Q(8, 25) - 15 * 532 * radius > Q(1, 5)


def bridge():
    p = gzip.open("exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz", "rt")
    C = json.load(p)
    assert C["class_sizes"] == [1] * 16
    centers = {}
    for s in C["pairs"]:
        u, v, w = map(Q, s["extra"])
        assert w == -Q(3, 1000)
        t = -v / (2 * w)
        assert u == w * t * t
        i, j = s["a"], s["b"]
        centers[i, j] = t
        assert abs(dot(P[i], P[j]) - ball(t)) < ball("1e-12")
        assert dot(P[i], P[j]) > ball(s["lo"]) + ball("0.01")
        assert dot(P[i], P[j]) < ball(s["hi"]) - ball("0.01")
    assert set(centers) == set(pairs)
    # Use the sharp bound from the separate typed verification.
    eta = Q("8.6e-6")
    assert Q("92.911655302545") - Q("92.91165530254478") < Q(".003") * eta**2
    assert eta + 11 * Q("1e-12") < Q("1e-5")
    assert (1 + Q(3, 16)) ** 2 < 2  # (sqrt(2)-1) * (16/3) > 1
    print("PASS  120 penalty coefficients and centers, alignment radius")


def main():
    e0, g0 = energy_gradient(P)
    assert e0 < ball("92.911655302545") and g0 < ball("49e-32")
    hessian()
    bridge()
    assert all(abs(t - u) < ball("1e-18") for x, y in zip(P, Y) for t, u in zip(x, y))
    e1, g1 = energy_gradient(Y)
    assert g1 < ball("49e-200")
    prefix = "92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646"
    assert e1 - ball("1.6e-198") > ball(prefix) and e1 < ball(prefix) + ball("1e-100")
    print(
        "PASS  540-bit ball calculation. The minimum lies above the following truncation by less than 10^-100."
    )
    print(prefix)


if __name__ == "__main__":
    main()
