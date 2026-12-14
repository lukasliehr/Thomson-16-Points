"""Rational verifier for two root groups and three classes. No solver or old reports.
See ../PROOF.md. Requires python-flint and the integer subdivision checker."""

from pathlib import Path
from itertools import combinations_with_replacement, product
from math import comb, prod
import subprocess, sys, json
from flint import fmpq as Q, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run without -O")
ring = fmpq_mpoly_ctx.get(["X", "Y", "Z"])
X, Y, Z = ring.gens()
one = X * 0 + 1
dlim = 24
TARGET = Q(92911655303, 10**9)


def key(t):
    return "".join(map(str, t))


def slots(t):
    a, b, c = t
    return ((a, b), (a, c), (b, c))


def box(e):
    return {(0, 1): (Q(3, 10), Q(19, 25)), (0, 2): (Q(-1), Q(3, 10))}.get(e, (Q(-1), Q(19, 25)))


def cheb(t, n):
    r = [one, t]
    while len(r) <= n:
        r.append(2 * t * r[-1] - r[-2])
    return r


def leg(t, n):
    p = [one, t]
    for k in range(2, n + 1):
        p.append(((2 * k - 1) * t * p[-1] - (k - 1) * p[-2]) * Q(1, k))
    return p


def f(t, pair=False):
    if pair:
        q = Q(5194938532, 10**10)
        assert 4 * (1 - q) ** 2 >= Q(2, 5) * (1 + q) ** 2
        P = leg((10 * t + 1) * Q(1, 9), dlim)
    else:
        q = Q(4854314511, 10**10)
        assert 4 * (1 - q) ** 2 >= Q(12, 25) * (1 + q) ** 2
        P = leg((25 * t + 3) * Q(1, 22), dlim)
    return (sum(q**j * p for j, p in enumerate(P)) - q ** (dlim + 1) / (1 - q)) * ((1 + q) / 2)


def gram(B, n, unit):
    assert len(B) == n and all(len(r) == n for r in B)
    return [[Q(sum(x * y for x, y in zip(r, s)), unit**2) for r in B] for s in B]


def tensor(p, degree=dlim):
    """Power coefficients on [0,1]^3 to Bernstein. Integer common scaling."""
    from math import lcm

    D = lcm(*(comb(degree, k) for k in range(degree + 1)))
    A = [[D * comb(i, j) // comb(degree, j) for i in range(degree + 1)] for j in range(degree + 1)]
    raw = p.to_dict()
    den = lcm(*(int(z.denominator) for z in raw.values()))
    v = {tuple(map(int, k)): int(y.numerator) * (den // int(y.denominator)) for k, y in raw.items()}
    for axis in range(3):
        cols = {}
        for (i, j, k), value in v.items():
            assert i <= degree
            a = cols.setdefault((j, k), [])
            a.append((i, value))
        v = {}
        for (j, k), a in cols.items():
            arr = [0] * (degree + 1)
            for i, y in a:
                for h in range(i, degree + 1):
                    arr[h] += A[i][h] * y
            for h, y in enumerate(arr):
                if y:
                    v[j, k, h] = y
    return [v.get(ijk, 0) for ijk in product(range(degree + 1), repeat=3)], den * D**3


class Check:
    def __init__(self, data):
        d = data["degree"]
        assert d in (3, 7, "pair")
        self.pair = d == "pair"
        self.sizes = [2, 14] if self.pair else [1, d, 15 - d]
        labels = range(len(self.sizes))
        self.T = [t for t in combinations_with_replacement(labels, 3) if t.count(0) <= self.sizes[0]]
        self.P = [e for e in combinations_with_replacement(labels, 2) if e.count(0) <= self.sizes[0]]
        self.W = {
            e: {
                t: self.sizes[k] - e.count(k)
                for k in labels
                if self.sizes[k] > e.count(k)
                for t in [tuple(sorted(e + (k,)))]
            }
            for e in self.P
        }
        self.unit = unit = 2 ** data["scale"]
        self.C = {t: Q(data["c"][key(t)], unit) for t in self.T}
        self.h = {
            e: {
                t: [Q(a, unit) for a in data["h"][key(e)][key(t)]]
                for t in self.W[e]
                if key(t) in data["h"][key(e)]
            }
            for e in self.P
        }
        assert all(len(self.W[e]) == len(self.h[e]) + 1 for e in self.P)
        self.F = [[gram(B, len(group) - k, unit) for k, B in enumerate(group)] for group in data["roots"]]
        assert len(self.F) == 2
        self.Z = [gram(B, len(self.sizes), unit) for B in data["zonal"]]

    def count(self, t):
        return prod(comb(n, t.count(i)) for i, n in enumerate(self.sizes))

    def constant(self):
        val = sum(self.count(t) * self.C[t] for t in self.T)
        for i, n in enumerate(self.sizes):
            val -= n * (sum(sum(row) for row in self.F[int(i > 0)][0]) + sum(z[i][i] for z in self.Z))
        return val

    def S(self, a, u, v, t):
        group = self.F[int(a > 0)]
        U, V = cheb(u, len(group)), cheb(v, len(group))
        A = t - u * v
        W = (1 - u * u) * (1 - v * v)
        R = [one, A]
        val = 0
        for k, F in enumerate(group):
            if k >= 2:
                R.append(2 * A * R[-1] - W * R[-2])
            val += R[k] * sum(
                U[i] * sum(coef * V[j] for j, coef in enumerate(row)) for i, row in enumerate(F)
            )
        return val

    def share(self, e, t, w, x):
        hs = {s: sum(y * z for y, z in zip(vals, cheb(x, len(vals))[1:])) for s, vals in self.h[e].items()}
        if t in hs:
            return hs[t]
        A = f(w, self.pair) - sum(self.W[e][s] * hs[s] for s in hs)
        A -= sum(2 * self.S(a, one, w, w) + self.S(a, w, w, one) for a in e)
        A -= sum(2 * z[e[0]][e[1]] * p for z, p in zip(self.Z, leg(w, len(self.Z))[1:]))
        return A * Q(1, self.W[e][t])

    def polynomial(self, T):
        t = []
        P = -self.C[T]
        for x, e in zip([X, Y, Z], slots(T)):
            l, u = ((Q(19, 25) if e == (0, 0) else Q(-1)), Q(4, 5)) if self.pair else box(e)
            w = l + (u - l) * x
            t.append(w)
            P += self.share(e, T, w, 2 * x - 1)
        u, v, w = t
        P -= 2 * (self.S(T[0], u, v, w) + self.S(T[1], u, w, v) + self.S(T[2], v, w, u))
        det = 1 + 2 * u * v * w - u * u - v * v - w * w
        return P, det


def test_box(t, P, D, executable):
    A, den = tensor(P)
    G, denG = tensor(D)
    e = 46
    while max(map(abs, A)) * (1 << e) > (1 << 60) * den:
        e -= 1
    assert e > 26
    a = [(x << e) // den for x in A]
    g = [-((-x << 46) // denG) for x in G]
    assert max(map(abs, g)) < 1 << 61
    print(key(t), "scale", e, "magnitude", max(map(abs, a)) / (1 << e), flush=True)
    args = [str(executable), str(dlim)]
    out = subprocess.run(args, input=" ".join(map(str, a + g)), text=True, check=True, capture_output=True)
    loss, nodes = map(int, out.stdout.split())
    assert loss >= 0 and nodes > 0
    return Q(loss, 1 << e), nodes


def verify(data, executable, case):
    assert data["degree"] == case
    chk = Check(data)
    B = chk.constant()
    print("raw bound", float(B), "d", data["degree"], flush=True)
    total = 0
    for t in chk.T:
        loss, nodes = test_box(t, *chk.polynomial(t), executable)
        cost = loss * chk.count(t)
        B -= cost
        total += nodes
        print("  nodes", nodes, "  cost", float(cost), flush=True)
    print("verified bound", float(B), "nodes", total, flush=True)
    if B <= TARGET:
        raise ValueError("not sufficient")
    print("PASS  case", case, "excluded, excess in units of 1e-9 >=", int((B - TARGET) * 10**9))


if __name__ == "__main__":
    verify(
        json.loads(Path(sys.argv[1]).read_text()),
        Path(sys.argv[2]).resolve(),
        "pair" if sys.argv[3] == "pair" else int(sys.argv[3]),
    )
