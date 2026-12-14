"""Generate the marked-pair data. All checks on generated files are Lean proofs."""

from pathlib import Path
import math
import json
import sys
from fractions import Fraction as Q

BASE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(BASE / "Certificates/Reference/smaller/stationary"))
import check as orig
import univariate as un

K = 10**9 * 2**80


def harmonics(data):
    h = data["h"]
    P = un.legendre(len(h) - 1)
    comp = []
    poly = [Q(0)]
    for n, hn in enumerate(h):
        poly = un.padd(poly, [a * hn for a in P[n]])
        if n == 0 or hn == 0:
            continue
        D = P[n]
        for m in range(n + 1):
            den = math.lcm(*(x.denominator for x in D))
            g = math.gcd(*(int(x * den) for x in D))
            f = Q(g, den)
            G = [int(x / f) for x in D]
            gamma = Q((1 + int(m > 0)) * math.factorial(n - m), math.factorial(n + m))
            w = hn * gamma * f * f
            beta = data["ws"].get(f"{n},{m}", 0) * f / w / 4 ** (n + m)
            b = round(beta * K)
            if m % 2 == 0:
                data["ws"][f"{n},{m}"] = Q(b, K) * 4 ** (n + m) * w / f
            comp.append((w, G, (n - m) % 2, m, b))
            D = [i * c for i, c in enumerate(D) if i]
    den = math.lcm(
        h[0].denominator,
        *(x.denominator for x in poly),
        *(w.denominator for w, *_ in comp),
    )
    if len(poly) % 2 == 0:
        poly.append(Q(0))
    coeff = [int(v * den) for v in poly]
    const = int(h[0] * den)
    norm = [1, 2]
    for k in range(2, 17):
        norm.append(4 * norm[-1] + 4 * norm[-2])
    size = (
        sum(abs(i) for i in coeff)
        + const
        + sum(
            int(den * w) * sum(abs(i) for i in G) ** 2 * norm[k]
            for w, G, o, k, b in comp
        )
    )
    assert size.bit_length() < 95
    return (
        den,
        coeff,
        const,
        [(int(w * den), G[o::2], o, k, b) for w, G, o, k, b in comp],
    )


def curve(data, t0, t1):
    a = round((1 / math.sqrt(float(2 - 2 * t0))) * (1 << 24))
    w = Q(a, 2**24)
    lower = orig.P(Q(3, 2) * w) - w**3 * (1 - orig.P({(0, 0, 1): Q(1)}))
    poly = orig.polynomial(data, t0)
    t = orig.P({(0, 0, 1): Q(1)})
    z = orig.powers((t - t0) * Q(1, 1 - t0), 3)
    f0 = Q(math.isqrt(int(10**28 / (2 - 2 * t0))), 10**14)
    prev = f0 * sum(Q(math.comb(2 * k, k), 4**k) * z[k] for k in range(4))
    delta = orig.P({(3, 3, 0): Q(1)}) * (1 + data["c"] * (1 + t)) * (lower - prev)
    return a, poly + delta


def generate(top, cap):
    import generate as g

    g.T = top
    g.TOP = cap
    file = Path(__file__).with_name("upper.json")
    if not file.exists():
        file.write_text(json.dumps(g.generate(), indent=1) + "\n")
    return json.loads(file.read_text(), parse_float=Q)


def partition(F, t0, t1):
    d = math.lcm(t0.denominator, t1.denominator)
    l = int(t0 * d)
    h = int(t1 * d)
    width = h - l
    n = max(k for i, j, k in F)
    rows = [{} for _ in range(n + 1)]
    for (i, j, k), val in F.items():
        for a in range(k + 1):
            t = val * math.comb(k, a) * l ** (k - a) * width**a * d ** (n - k)
            for s in range(a, n + 1):
                rows[s][i, j] = rows[s].get((i, j), 0) + t * math.comb(n - a, s - a)
    return rows, (l, h, d, (d * width) ** n)


def bivar(rows, R, S):
    A = orig.bernmatrix(25, *R)
    B = orig.bernmatrix(25, *S)
    P = [[rows.get((i, j), 0) for j in range(26)] for i in range(26)]

    def tr(p, H):
        return [
            [sum(x * y for x, y in zip(c, r) if x and y) for r in H] for c in zip(*p)
        ]

    return tr(tr(P, A), B)


def tree(P, depth=0, w=1728):
    if all(min(row) > 0 for row in P):
        return f".leaf {w + 25 * depth if w else 1728}"
    assert depth < 36
    a, b = zip(*(orig.split(row) for row in zip(*P)))
    return f"(.cut {str(depth % 2 == 0).lower()} ({tree(a, depth + 1, w)}) ({tree(b, depth + 1, w)}))"


def signed(k):
    return f"({max(k, 0)},{max(-k, 0)})"


def lean_list(l):
    return "[" + ", ".join(l) + "]"


def mode_str(g):
    w, c, o, k, b = g
    return f"⟨{w},{lean_list(map(signed, c))},{str(bool(o)).lower()},{k // 2},{str(bool(k % 2)).lower()},{signed(b)}⟩"


def polys(rows):
    v = []
    for j in range(26):
        sub = [
            f"({i},{signed(rows.get((i, j), 0))})"
            for i in range(26)
            if rows.get((i, j), 0)
        ]
        if sub:
            v.append(f"⟨{j},{lean_list(sub)}⟩")
    return lean_list(v)


def emit(t0, t1, data, r, s, name, N=8192):
    data["c"] = Q(round(data["c"] * K), K)
    den, coeff, const, g = harmonics(data)
    a, poly = curve(data, t0, t1)
    F = {k: int(v * (2 * den * K**2)) for k, v in poly.items() if v}
    assert all(v * (2 * den * K**2) == F[k] for k, v in poly.items() if v)
    assert max(map(max, F)) <= 25
    rows, (l, h, d, scale) = partition(F, t0, t1)
    R = (Q(math.floor(r * N), N), Q(2 * N + 1, N))
    S = (Q(math.floor(s * N), N), Q(2 * N + 1, N))
    prefix = f"""module

public import N16.Separation.Layer

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

@[expose] public section

namespace N16.Separation.{name}

def data : PairData :=
  ⟨{den},{lean_list(map(signed, coeff))},{const},{sum(coeff)},
    {lean_list(map(mode_str, g))},{signed(int(data["c"] * K))},{a}⟩

def span : Span := ⟨{signed(l)},{signed(h)},{d},{scale}⟩
def x : Window := ⟨{int(R[0] * N)}, {2 * N + 1}, {N}⟩
def y : Window := ⟨{int(S[0] * N)}, {2 * N + 1}, {N}⟩

"""
    rs = []
    for i, p in enumerate(rows):
        M = sum(abs(v) for v in p.values())
        W = (M * (4 * N + 2) ** 50 + 1).bit_length() + 2
        T = tree(bivar(p, R, S), w=W if name.startswith("Band") else None)
        rs.append(f"p{i}")
        # The number of leaves determines the exact work of this layer.
        prefix += f"def p{i} : Slice := ⟨{polys(p)}, {T}⟩\n\n"
    prefix += f"def pieces := {lean_list(rs)}\n\n"
    prefix += "theorem expansion_ok : (difference data.h data.h0 (data.modes.map Mode.feat)).check = true := by decide +kernel\n"

    prefix += "theorem identity_ok : Fast.agrees 1024 23 data span pieces = true := by decide +kernel\n"
    prefix += "end N16.Separation." + name + "\n"
    (BASE / "Certificates" / "Separation" / f"{name}.lean").write_text(prefix)
