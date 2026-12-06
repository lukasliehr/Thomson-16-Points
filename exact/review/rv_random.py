#!/usr/bin/env python3
"""Reviewer's test 2: random certificates of every shape the format allows (written here directly as JSON objects, without
the author's certlib), compared three ways by rv_identity.run:

  A  the checker's P_T, K_ab against the formulas of STATEMENT.md evaluated independently,
  B  the identity of the proof (equations (1), (2), (c) summed) at random configurations, with tangent planes / complex
     numbers / Legendre polynomials,
  C  the number B recomputed in floating point by Chebyshev interpolation.

Shapes that are covered on purpose: classes of sizes 1 to 5 in any order, features [a, i] of the root's own class, the
feature g together with features [b, 0] at order 0, orders up to 4, blocks without columns, missing blocks, several
sum-of-squares blocks with the same weight, all eight weights, added polynomials of degree up to 4, intervals that reach
below -1, generous intervals [s0, s1], different exponents.

    python3 rv_random.py [SEEDS=40] [FIRST=0]
"""
import math
import os
import random
import sys
from fractions import Fraction
from math import comb, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))      # a mutant of the checker can be tested
import rv_identity                                                            # noqa: E402

EXTREME = False
SIZES = [[3], [4], [5], [1, 2], [2, 1], [1, 1, 1], [2, 2], [1, 3], [3, 1], [3, 1, 1], [1, 1, 2], [1, 2, 3], [2, 2, 2],
         [1, 1, 1, 1], [4, 1, 2], [1, 1, 2, 3], [2, 1, 1, 1, 1], [1, 4], [2, 3], [6]]


def rs(q):
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def sqrt_down(q, bits):
    """a rational <= sqrt(q) with denominator 2^bits"""
    return Fraction(isqrt((q.numerator << (2 * bits)) // q.denominator), 1 << bits)


def sqrt_up(q, bits):
    n = -((-q.numerator << (2 * bits)) // q.denominator)
    r = isqrt(n)
    if r * r < n:
        r += 1
    return Fraction(r, 1 << bits)


def dmat(rng, rows, cols, scale):
    e = rng.choice([0, 3, 10, 20, 36]) if not EXTREME else rng.choice([64, 300, 1000])
    if e == 0:
        scale = max(scale, 1.0)
    return {"e": e, "m": [[int(round(rng.gauss(0, scale) * 2 ** e)) for _ in range(cols)] for _ in range(rows)]}


def random_cert(seed, extreme=False):
    rng = random.Random(seed)
    sizes = SIZES[seed % len(SIZES)] if not extreme else [[3], [1, 2], [1, 1, 1], [2, 2], [1, 1, 2]][seed % 5]
    C, N = len(sizes), sum(sizes)
    edges = [(a, b) for a in range(C) for b in range(a, C) if a != b or sizes[a] >= 2]
    has = lambda a, b: a != b or sizes[a] >= 2
    obj = {"format": "N16-typed-cert-1", "name": f"rv-random-{seed}", "N": N, "class_sizes": sizes, "pairs": [], "roots": [],
           "zonal": [], "triples": []}
    for (a, b) in edges:
        lo = Fraction(rng.randint(-130, 30), 100)
        hi = min(Fraction(99, 100), lo + Fraction(rng.randint(10, 150), 100))
        rec = {"a": a, "b": b, "lo": rs(lo), "hi": rs(hi)}
        if rng.random() < 0.5:
            rec["extra"] = [rs(Fraction(rng.randint(-50, 50), 100)) for _ in range(rng.randint(1, 5))]
        s0 = sqrt_down(2 - 2 * hi, 30) * Fraction(rng.choice([100, 100, 97, 60]), 100)
        s1 = sqrt_up(2 - 2 * lo, 30) * Fraction(rng.choice([100, 100, 103, 150]), 100)
        rec["s0"], rec["s1"] = rs(s0), rs(s1)
        sh = {}
        for c in range(C):
            if sizes[c] - (c == a) - (c == b) > 0 and rng.random() < 0.85:
                e = rng.choice([0, 5, 20, 40])
                sh[str(c)] = {"e": e, "c": [int(round(rng.gauss(0, 1.0 if e else 2.0) * 2 ** e)) for _ in range(rng.randint(1, 13 if extreme else 7))]}
        rec["shares"] = sh
        mn = {}
        for key in ("lo", "hi"):
            if rng.random() < 0.7:
                mn[key] = dmat(rng, rng.randint(1, 15 if extreme else 8), rng.randint(0, 4), 0.3)
        rec["minor"] = mn
        obj["pairs"].append(rec)
    kmax = rng.randint(0, 4) if not extreme else rng.randint(5, 9)
    imax = rng.randint(0, 3) if not extreme else rng.randint(4, 7)
    for a in range(C):
        for k in range(kmax + 1):
            if rng.random() < 0.15:
                continue
            feats = []
            if k == 0 and rng.random() < 0.8:
                feats.append(["g"])
            for b in range(C):
                if has(a, b):
                    for i in range(imax + 1):
                        if rng.random() < 0.7:
                            feats.append([b, i])
            rng.shuffle(feats)
            cols = rng.randint(0, len(feats) + 1)
            obj["roots"].append({"a": a, "k": k, "feats": feats, "Y": dmat(rng, len(feats), cols, 0.4)})
    for n in (range(1, 11) if not extreme else (1, 7, 19, 26, 40)):
        if rng.random() < 0.4 or extreme:
            obj["zonal"].append({"n": n, "V": dmat(rng, C, rng.randint(0, C + 1), 0.4)})
    import itertools
    for t in itertools.combinations_with_replacement(range(C), 3):
        if any(t.count(i) > sizes[i] for i in set(t)) or rng.random() < 0.2:
            continue
        blocks = []
        for _ in range(rng.randint(0, 6)):
            w = rng.choice(["one", "lo0", "hi0", "lo1", "hi1", "lo2", "hi2", "det"])
            deg = rng.randint(0, 3) if not extreme else rng.randint(3, 5)
            blocks.append({"w": w, "deg": deg, "U": dmat(rng, comb(deg + 3, 3), rng.randint(0, 4), 0.3)})
        obj["triples"].append({"t": list(t), "blocks": blocks})
    return obj


def main():
    global EXTREME
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    EXTREME = len(sys.argv) > 3 and sys.argv[3] == "extreme"       # high orders and degrees, long numbers; looser tolerances
    bad = 0
    worst = {}
    for seed in range(first, first + n):
        obj = random_cert(seed, EXTREME)
        rng = random.Random(10 ** 6 + seed)
        if EXTREME:
            out = rv_identity.run(obj, f"seed {seed}", rng, configs=2, points=5, nodes=21, quiet=True, M=128, exact_eval=True)
            f = 1e4
        else:
            out = rv_identity.run(obj, f"seed {seed}", rng, configs=3, points=5, nodes=11, quiet=True, M=96)
            f = 1.0
        ok = (out["A_P"] < 1e-9 * f and out["A_K"] < 1e-9 * f and out["B_mine"] < 1e-9 * f and out["B_chk"] < 1e-9 * f and out["C_c"] < 1e-8 * f
              and out["C_eps"] < 1e-7 * f and out["C_r"] < 1e-12 and out["C_z"] < 1e-12 and out.get("C_B", 0) < 1e-8 * f
              and out["zonal_min"] > -1e-9 and out["C_top"] < 1e-9 * f and out["C_tail"] < 1e-9 * f)
        bad += not ok
        for k, v in out.items():
            if k not in ("B", "zonal_min"):
                worst[k] = max(worst.get(k, 0.0), v)
        print(f"seed {seed}: classes {obj['class_sizes']}, B = {out['B']:.6e}: " + ", ".join(f"{k} {v:.1e}" for k, v in out.items() if k != "B")
              + ("   ok" if ok else "   FAILED"), flush=True)
    print(f"{n - bad} of {n} random certificates agree; largest discrepancies: " + ", ".join(f"{k} {v:.1e}" for k, v in worst.items()))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
