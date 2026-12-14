"""Translate the zonal proof to an independent exact interpolation check.
This file uses no project imports. Its stdout is a binary stream to energy.cpp.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
from itertools import combinations
import gzip, json, struct, sys

if not __debug__:
    raise RuntimeError("Assertions required")
out = sys.stdout.buffer


def report(*s):
    print(*s, file=sys.stderr, flush=True)


B = Path("smaller/zonal")
pairs = list(combinations(range(16), 2))
theta = Q(3, 10)
cap = Q(717, 1000)
# Common-neighbor numbers other than zero affect only noncontacts.
I = [(theta, cap), (Q(1, 2), cap), (-1, Q(-3, 20))]
I.extend((2 * k * theta**2 / (1 + (k - 1) * cap) - 1, theta) for k in range(1, 7))
I.extend([(theta, Q(2, 5)), (Q(2, 5), cap)])
assert len(I) == 11


def interpolate():
    # Degree 12, determined at 13 equidistant points. Invert the evaluation
    # matrix by rational operations without using any change-of-basis code.
    M = [[Q(comb(12, k) * i**k * (12 - i) ** (12 - k), 12**12) for k in range(13)] for i in range(13)]
    V = [m + [int(i == j) for j in range(13)] for i, m in enumerate(M)]
    for j in range(13):
        assert V[j][j] != 0
        v = V[j] = [z / V[j][j] for z in V[j]]
        for k, r in enumerate(V):
            if k != j:
                V[k] = [x - r[j] * y for x, y in zip(r, v)]
    assert all(r[j] == int(i == j) for i, r in enumerate(V) for j in range(13))
    assert all(isinstance(z, Q) for r in V for z in r)
    return [r[13:] for r in V]


def values(r):
    t = 1 - r * r / 2
    # Pack the polynomials 1, -2r P_j(1-r^2/2), r.
    return (
        Q(1),
        -2 * r * t,
        -r * (3 * t * t - 1),
        -r * (5 * t**3 - 3 * t),
        -r * (35 * t**4 - 30 * t**2 + 3) / 4,
        -r * (63 * t**5 - 70 * t**3 + 15 * t) / 4,
        r,
    )


def tables():
    W = interpolate()
    for lo, hi in I:
        left = Q(isqrt(int(10**18 * (2 - 2 * hi))), 10**9)
        right = Q(isqrt(int(10**18 * (2 - 2 * lo))) + 1, 10**9)
        assert 0 < left < right and left**2 <= 2 - 2 * hi and right**2 >= 2 - 2 * lo
        step = (right - left) / 32
        for j in range(32):
            a = left + step * j
            Y = [values(a + step * k / 12) for k in range(13)]
            for i, weights in enumerate(W):
                b = [sum(c * v for c, v in zip(weights, u)) for u in zip(*Y)]
                assert b[0] == 1 and b[-1] == a + i * step / 12 and b[-1] > 0
                scaled = [(1 << 36) * z / b[-1] for z in b[:-1]]
                bounds = [(z // 1, -((-z) // 1)) for z in scaled]
                assert all(abs(n) < 1 << 39 for v in bounds for n in v)
                out.write(struct.pack("<12q", *(n for v in bounds for n in v)))
    report("Exact interpolation tables built for 11 chord domains at degree 12.")


def slots(key):
    if key.startswith("16."):
        n, c, m = key.split(".")
        assert c == "0" * 16 and len(m) <= 64
        a = [int(m.zfill(64)[i : i + 4], 16) for i in range(0, 64, 4)]
        narrower = None
    else:

        def read(k):
            b = json.loads((Path("top30/cfg") / (k + ".json")).read_text())["pair_bounds"]
            return [tuple(map(Q, b[f"{i},{j}"])) for i, j in pairs]

        a = [0] * 16
        for (i, j), w in zip(pairs, read(key[:4] + "-whole")):
            assert w in ((theta, Q(19, 25)), (-1, theta))
            if w[0] == theta:
                a[i] |= 1 << j
                a[j] |= 1 << i
        narrower = read(key)
    assert all((a[i] >> i) & 1 == 0 and 4 <= a[i].bit_count() <= 6 for i in range(16))
    result = []
    for p, (i, j) in enumerate(pairs):
        e = (a[i] >> j) & 1
        assert e == ((a[j] >> i) & 1)
        k = (a[i] & a[j]).bit_count()
        pos = int(k == 0) if e else 2 + k
        if narrower is not None:
            l, r = narrower[p]
            lo, hi = I[pos]
            pos = I.index((max(lo, l), min(hi, r)))
        result.append(pos)
    return bytes(result)


def records(name, available, flat=False):
    nr = leaves = splits = 0
    with gzip.open(B / (name + ".gz"), "rb") as f:
        assert f.readline() == (b"N16-zonal-1\n" if flat else b"N16-zonal-branches-1\n")
        while line := f.readline():
            fields = line.decode("ascii").split()
            if flat:
                assert fields[1:] == ["5", "4"]
                assert f.read(5) == bytes([9, 3, 4, 3, 2])
            else:
                assert len(fields) == 1
            key = fields[0]
            available.remove(key)
            ids = slots(key)
            nr += 1
            todo = [(bytes(120), bytes([32]) * 120)]
            while todo:
                lo, hi = todo.pop()
                p = 120 if flat else f.read(1)[0]
                if p == 120:
                    buf = f.read(672)
                    assert len(buf) == 672
                    out.write(ids + lo + hi + buf)
                    leaves += 1
                    continue
                assert p < 120
                m = f.read(1)
                assert lo[p] < m[0] < hi[p]
                todo.append((lo[:p] + m + lo[p + 1 :], hi))
                todo.append((lo, hi[:p] + m + hi[p + 1 :]))
                splits += 1
    assert leaves == nr + splits
    report(name, nr, "records", leaves, "leaves")
    return leaves


def main():
    tables()
    g = set(gzip.open("smaller/results/full-graphs.txt.gz", "rt").read().split())
    top = set(Path("smaller/results/required-top.txt").read_text().split())
    assert len(g) == 53765 and len(top) == 10
    total = 0
    for name in ["fast", "additional", "additional-trees", "additional-end", "second", "third", "fourth"]:
        total += records(name, g, name in ("fast", "additional"))
    assert not g and total == 170997
    for name in ["slabs", "g004", "g007"]:
        total += records(name, top)
    assert not top and total == 263418
    report("PASS  all expected records consumed once, with complete splits.")


if __name__ == "__main__":
    main()
