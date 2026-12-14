"""Exact verifier for graph-dependent zonal witnesses. The search is separate.
The only C++ operation evaluates fixed-point linear forms and takes minima.
"""

from pathlib import Path
import math, sys, ctypes as ct, subprocess, tempfile, gzip, argparse
from fractions import Fraction as Q
from array import array

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "solve"))
from tight import intervals

U = Q("92.911655303")
if not __debug__:
    raise RuntimeError("Assertions required")


def polynomials(d):
    # Legendre series in the chord r. t=1-r^2/2.
    T = [[Q(1)], [Q(1), Q(0), -Q(1, 2)]]
    for l in range(1, d):
        p = [Q(0)] * (len(T[-1]) + 2)
        for i, v in enumerate(T[-1]):
            p[i] += (2 * l + 1) * v
            p[i + 2] -= Q(2 * l + 1, 2) * v
        for i, v in enumerate(T[-2]):
            p[i] -= l * v
        T.append([v / (l + 1) for v in p])
    return [[Q(1)]] + [[Q(0)] + [-2 * v for v in p] for p in T[1:]]


def bernstein(p, a, b, n):
    # Change variable r=a+(b-a)*s and elevate all terms to degree n.
    x = [
        sum(p[j] * math.comb(j, i) * a ** (j - i) for j in range(i, len(p))) * (b - a) ** i / math.comb(n, i)
        for i in range(len(p))
    ]
    return [sum(x[k] * math.comb(i, k) for k in range(min(i + 1, len(x)))) for i in range(n + 1)]


def parts(coeffs, depth):
    if not depth:
        yield coeffs
        return
    left = [coeffs[0]]
    right = [coeffs[-1]]
    v = coeffs
    while len(v) > 1:
        v = [(a + b) / 2 for a, b in zip(v, v[1:])]
        left.append(v[0])
        right.append(v[-1])
    yield from parts(left, depth - 1)
    yield from parts(right[::-1], depth - 1)


def chord(t):
    return math.isqrt(int((2 - 2 * t) * 10**18))


def table(d, depth, bounds):
    n = 2 * d + 1
    polys = polynomials(d)
    values = array("q")
    for lo, hi in bounds:
        a, b = Q(chord(hi), 10**9), Q(chord(lo) + 1, 10**9)
        assert 0 < a <= b and a * a <= 2 - 2 * hi and b * b >= 2 - 2 * lo
        rows = [parts(bernstein(poly, a, b, n), depth) for poly in polys + [[Q(0), Q(1)]]]
        for segment in zip(*rows, strict=True):
            for row in zip(*segment, strict=True):
                den = row[-1]
                assert den > 0
                for v in row[:-1]:
                    scaled = (v * (1 << 26)) // den
                    assert abs(scaled) <= 1 << 28
                    values.append(scaled)
    count = (1 << depth) * (n + 1)
    assert values.itemsize == 8 and len(values) == len(bounds) * count * (d + 1)
    return (ct.c_int64 * len(values)).from_buffer(values), count


def kernel(folder):
    lib = Path(folder) / "bound.so"
    subprocess.run(
        [
            "g++",
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            str(here / "minimum.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
    )
    fn = ct.CDLL(str(lib)).check_bound
    fn.argtypes = [
        ct.c_int,
        ct.c_int,
        ct.c_int,
        ct.POINTER(ct.c_int64),
        ct.c_char_p,
        ct.c_char_p,
        ct.c_char_p,
        ct.c_char_p,
    ]
    fn.restype = ct.c_int64
    return fn


class Proof:
    def __init__(self, fn, d, depth, slabs=False):
        assert 1 <= d <= 12 and 0 <= depth <= 10
        self.fn = fn
        self.d = d
        self.depth = depth
        self.bounds = [(Q(3, 10), Q(717, 1000)), (Q(1, 2), Q(717, 1000)), (Q(-1), Q(-3, 20))]
        self.bounds += [
            (2 * m * Q(3, 10) ** 2 / (1 + (m - 1) * Q(717, 1000)) - 1, Q(3, 10)) for m in range(1, 7)
        ]
        if slabs:
            self.bounds.extend([(Q(3, 10), Q(2, 5)), (Q(2, 5), Q(717, 1000))])
        self.ids = {b: i for i, b in enumerate(self.bounds)}
        self.coeffs, self.count = table(d, depth, self.bounds)

    def bound(self, k, ranks, buf, cuts=None):
        assert len(ranks) == self.d and max(ranks) <= 16 and len(buf) == 32 * sum(ranks)
        assert k.startswith("16.") and sys.byteorder == "little"
        slots = bytes(self.ids[t] for _, t in intervals(k))
        assert len(slots) == 120
        return self.evaluate(slots, ranks, buf, cuts)

    def evaluate(self, slots, ranks, buf, cuts=None):
        assert len(slots) == 120 and len(ranks) == self.d and max(ranks) <= 16
        assert sys.byteorder == "little" and len(buf) == 32 * sum(ranks)
        assert cuts is None or len(cuts) == 240
        return Q(self.fn(self.d, self.count, len(self.bounds), self.coeffs, slots, ranks, buf, cuts), 1 << 42)


def load(path):
    with gzip.open(path, "rb") as f:
        assert f.readline() == b"N16-zonal-1\n"
        while 1:
            line = f.readline()
            if not line:
                break
            key, deg, depth = line.decode("ascii").split()
            ranks = f.read(int(deg))
            assert len(ranks) == int(deg)
            buf = f.read(sum(ranks) * 32)
            yield key, int(deg), int(depth), ranks, buf


def replay(paths, graphs):
    excluded = {}
    cache = {}
    with tempfile.TemporaryDirectory() as tmp:
        fn = kernel(tmp)
        for path in paths:
            for k, d, depth, ranks, buf in load(path):
                assert k in graphs and k not in excluded
                if (d, depth) not in cache:
                    cache[d, depth] = Proof(fn, d, depth)
                bound = cache[d, depth].bound(k, ranks, buf)
                assert bound > U, (k, bound)
                excluded[k] = bound
            print(
                path.name,
                "cumulative",
                len(excluded),
                "lowest bound, rounded down in units of 1e-12",
                int(min(excluded.values()) * 10**12),
                flush=True,
            )
    return graphs - set(excluded)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, default=here.parent / "results/unlisted.txt.gz")
    p.add_argument("--emit", type=Path)
    p.add_argument("--check", type=Path)
    p.add_argument("paths", nargs="+", type=Path)
    opt = p.parse_args()
    with gzip.open(opt.input, "rt") as f:
        G = f.read().split()
    assert len(set(G)) == len(G)
    left = replay(opt.paths, set(G))
    text = "".join(k + "\n" for k in sorted(left))
    if opt.emit:
        opt.emit.write_bytes(gzip.compress(text.encode(), mtime=0))
    if opt.check:
        with gzip.open(opt.check, "rt") as f:
            assert text == f.read()
    print("PASS  zonal exclusions", len(G) - len(left), "remaining", len(left))


if __name__ == "__main__":
    main()
