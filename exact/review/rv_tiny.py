#!/usr/bin/env python3
"""Reviewer's test 6: certificates of my own for tiny cells whose true minimum is known.

    python3 rv_tiny.py build              hand-built certificates (two-point bound with a tangent line), every class structure
    python3 rv_tiny.py climb [SECONDS=60] [SEED=1] [CASE]
                                          an adversary: random changes of all blocks of a certificate that are kept when the
                                          checker's B grows; B must never exceed the true minimum of the cell

build.  N points, cell: every inner product in [-1, 9/10].  With the line  a + b t  that touches f at t0 = -1/(N - 1),
    E >= sum_pairs (a + b t) >= C(N,2) a - b N/2 = C(N,2) f(t0)        (because |sum x|^2 >= 0),
which is the true minimum for N = 3 (sqrt 3) and N = 4 (the regular tetrahedron, 3.674234614...) and a valid bound
6.324555... below the true minimum 6.474691494... for N = 5.  As a certificate of the format: constant shares h, the
two-point matrix C^(1) = v v^T with all entries v^2 = b/2, and for the minorant the identity
    1 - s K(1 - s^2/2) = kappa (s - s*)^2 (s + 2 s*) + alpha s + beta,
split into (1 + xi) sigma_lo + (1 - xi) sigma_hi.  All numbers are rounded to multiples of 2^-60 in the safe direction.
The same bound must come out for every way of grouping the N points into classes (this tests how the checker counts
classes of several points), and it must not exceed the true minimum.
"""
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction
from math import comb, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_opt                                                                 # noqa: E402
import check16                                                                # noqa: E402

E = 60
ONE = 1 << E


def fl(q):
    """floor of a rational to a multiple of 2^-E, as an integer numerator"""
    return (q.numerator << E) // q.denominator


def sqrt_fl(q, bits=200):
    """a rational <= sqrt(q), accurate to 2^-bits"""
    return Fraction(isqrt((q.numerator << (2 * bits)) // q.denominator), 1 << bits)


def cbrt_fl(q, bits=200):
    n = (q.numerator << (3 * bits)) // q.denominator
    r = int(round(n ** (1.0 / 3))) if n < 2 ** 900 else 1 << (n.bit_length() // 3)
    for _ in range(400):                                 # Newton, then exact adjustment
        r2 = (2 * r + n // (r * r)) // 3
        if abs(r2 - r) <= 1:
            r = r2
            break
        r = r2
    while r ** 3 > n:
        r -= 1
    while (r + 1) ** 3 <= n:
        r += 1
    return Fraction(r, 1 << bits)


def rs(q):
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def two_point_cert(sizes, lo=Fraction(-1), hi=Fraction(9, 10), slack=0):
    C, N = len(sizes), sum(sizes)
    t0 = Fraction(-1, N - 1)
    sstar = sqrt_fl(2 - 2 * t0)
    kappa = 1 / (2 * sstar ** 3)                         # f'(t0) / 2, slightly too large or small does not matter: see below
    v = isqrt(fl(kappa) * ONE)                           # v / 2^E <= sqrt(kappa)
    kr = Fraction(v * v, ONE * ONE)                      # the entry of C^(1) that the checker will compute
    sr = Fraction(fl(cbrt_fl(1 / (2 * kr))), ONE)        # 2 kr sr^3 <= 1
    beta = 1 - 2 * kr * sr ** 3
    h = fl((3 * kr * sr * sr - 2 * kr) / (N - 2)) - slack  # (N - 2) h + 2 kr <= 3 kr sr^2
    hq = Fraction(h, ONE)
    alpha = 3 * kr * sr * sr - (N - 2) * hq - 2 * kr
    assert alpha >= 0 and beta >= 0
    s0 = Fraction(fl(sqrt_fl(2 - 2 * hi)), ONE)
    s1 = sqrt_fl(2 - 2 * lo)
    s1 = Fraction(-((-s1.numerator << E) // s1.denominator) + 1, ONE)      # rounded up
    assert 0 < s0 and s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo
    m, rho = (s0 + s1) / 2, (s1 - s0) / 2
    minor = {}
    for key, s_end in (("lo", s1), ("hi", s0)):          # sigma_lo carries the values at xi = +1, sigma_hi those at xi = -1
        l1 = (s_end + 2 * sr) / 2
        l2 = (alpha * s_end + beta) / 2
        a = sqrt_fl(kr * l1)
        b = sqrt_fl(l2)
        rnd = lambda q: (2 * q.numerator * ONE + q.denominator) // (2 * q.denominator)
        minor[key] = {"e": E, "m": [[rnd(a * (m - sr)), rnd(b)], [rnd(a * rho), 0]]}
    obj = {"format": "N16-typed-cert-1", "name": f"rv-tiny-{sizes}", "N": N, "class_sizes": list(sizes), "pairs": [], "roots": [],
           "zonal": [{"n": 1, "V": {"e": E, "m": [[v] for _ in range(C)]}}], "triples": []}
    for a in range(C):
        for b in range(a, C):
            if a == b and sizes[a] < 2:
                continue
            sh = {str(c): {"e": E, "c": [h]} for c in range(C) if sizes[c] - (c == a) - (c == b) > 0}
            obj["pairs"].append({"a": a, "b": b, "lo": rs(lo), "hi": rs(hi), "s0": rs(s0), "s1": rs(s1), "shares": sh,
                                 "minor": json.loads(json.dumps(minor))})
    return obj


def compositions(N):
    """all ways of writing N as an ordered sum of positive integers"""
    if N == 0:
        yield []
        return
    for first in range(1, N + 1):
        for rest in compositions(N - first):
            yield [first] + rest


TRUE_MIN = {3: math.sqrt(3.0), 4: 6.0 / math.sqrt(8.0 / 3.0), 5: 6.474691494688162}


def build():
    bad = 0
    os.makedirs(os.path.join(HERE, "out", "tiny"), exist_ok=True)
    for N in (3, 4, 5, 6):
        vals = set()
        for sizes in compositions(N):
            obj = two_point_cert(sizes)
            ct = check16.Cert(obj)
            res = check16.verify(ct)
            B = check16.as_fraction(res["bound"])
            vals.add(B)
            if sizes in ([N], [1] * N, [1, N - 1], [N - 1, 1]):
                json.dump(obj, open(os.path.join(HERE, "out", "tiny", f"tiny-{'_'.join(map(str, sizes))}.cert.json"), "w"))
        t0 = -1.0 / (N - 1)
        lp = comb(N, 2) / math.sqrt(2 - 2 * t0)
        true = TRUE_MIN.get(N)
        if true is None:
            true = rv_opt.free_minimum(N, random.Random(3), tries=6)[0]
        spread = float(max(vals) - min(vals))
        ok = float(max(vals)) <= lp + 1e-15 and float(max(vals)) <= true + 1e-15 and spread < 1e-14 and lp - float(min(vals)) < 1e-12
        exact = ""
        if N in (3, 4):                                  # the true minimum is sqrt(3), sqrt(27/2): compare exactly through the squares
            sq = Fraction(3) if N == 3 else Fraction(27, 2)
            below = all(B > 0 and B * B < sq for B in vals)
            ok &= below
            exact = f"; EXACT: every bound below the true minimum: {below} (true minimum - bound = {float(sq - max(vals) ** 2) / (2 * true):.2e})"
        bad += not ok
        print(f"N = {N}: {len(list(compositions(N)))} class structures, bounds between {float(min(vals)):.15f} and {float(max(vals)):.15f} "
              f"(spread {spread:.1e}); two-point bound C(N,2) f(t0) = {lp:.15f}; true minimum {true:.15f}; "
              f"bound - two-point bound = {float(max(vals)) - lp:+.2e}{exact}  {'ok' if ok else 'FAILED'}")
    return bad


def perturb(trials=2000, seed=1):
    """The hand-built certificates for N = 3, 4 with the constant of the shares and the two-point factor moved by random
    amounts between 1e-15 and 1e-1 in both directions (the minorant blocks stay as they are, so the checker has to make up for
    every excess of K over f by its eps).  The bound must stay below the true minimum: tested exactly (B^2 < 3, B^2 < 27/2)."""
    rng = random.Random(seed)
    worst = None
    above = 0
    for trial in range(trials):
        N = rng.choice([3, 4])
        sizes = rng.choice(list(compositions(N)))
        obj = two_point_cert(sizes)
        dh = int(rng.choice([-1, 1, 1, 1]) * 10 ** rng.uniform(-15, -1) * ONE)
        dv = int(rng.choice([-1, 1]) * 10 ** rng.uniform(-15, -1) * ONE) if rng.random() < 0.6 else 0
        for p in obj["pairs"]:
            for sh in p["shares"].values():
                sh["c"][0] += dh
        for row in obj["zonal"][0]["V"]["m"]:
            row[0] += dv
        if rng.random() < 0.2:                           # sometimes without one or both minorant blocks
            for p in obj["pairs"]:
                p["minor"].pop(rng.choice(["lo", "hi"]))
        B = check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])
        true2 = Fraction(3) if N == 3 else Fraction(27, 2)
        gap = (math.sqrt(float(true2)) - float(B))
        if B > 0 and B * B >= true2:
            above += 1
            print(f"  !!! N = {N}, classes {sizes}, shares + {dh}/2^60, factor + {dv}/2^60: B = {float(B):.15f} is not below the true minimum: SOUNDNESS BUG")
        if worst is None or gap < worst[0]:
            worst = (gap, N, sizes, dh, dv)
    print(f"perturbed tight certificates: {trials} trials, {above} with a bound at or above the true minimum; "
          f"smallest (true minimum - bound) = {worst[0]:.3e} (N = {worst[1]}, classes {worst[2]}, shares {worst[3]:+d}/2^60, factor {worst[4]:+d}/2^60)  "
          f"{'ok' if not above else 'FAILED'}")
    return above


def resize():
    """The hand-built certificates with WRONG class sizes: the certificate made for one grouping of N points is given the
    class sizes of another grouping (same number of classes, N' = 3..8 points).  The checker either refuses the file (the
    pair types or shares do not fit) or computes a bound for the cell with the new sizes - which must not exceed the true
    minimum for N' points (known values; cell: all inner products in [-1, 9/10], which contains the minimizers)."""
    true = {3: 1.7320508075688772, 4: 3.6742346141747673, 5: 6.474691494688162, 6: 9.985281374238568, 7: 14.452977414,
            8: 19.675287861}
    done = refused = above = 0
    worst = None
    for N in (3, 4, 5, 6):
        for sizes in compositions(N):
            base = two_point_cert(sizes)
            for N2 in range(3, 9):
                for sizes2 in compositions(N2):
                    if len(sizes2) != len(sizes) or sizes2 == sizes:
                        continue
                    obj = json.loads(json.dumps(base))
                    obj["class_sizes"] = list(sizes2)
                    obj["N"] = N2
                    try:
                        B = float(check16.as_fraction(check16.verify(check16.Cert(obj))["bound"]))
                    except check16.Reject:
                        refused += 1
                        continue
                    done += 1
                    gap = true[N2] - B
                    if worst is None or gap < worst[0]:
                        worst = (gap, sizes, sizes2, B)
                    if gap < -1e-9:
                        above += 1
                        print(f"  !!! certificate of {sizes} read with the sizes {sizes2}: B = {B:.9f} > true minimum {true[N2]:.9f}: SOUNDNESS BUG")
    print(f"wrong class sizes: {done} files accepted (bound computed), {refused} refused; bounds above the true minimum: {above}; "
          f"smallest (true minimum - bound) = {worst[0]:.3e} (certificate of {worst[1]} read with the sizes {worst[2]}, B = {worst[3]:.9f})  "
          f"{'ok' if not above else 'FAILED'}")
    return above


# ---------------------------------------------------------------------------------------------- the adversary
def add_blocks(obj, rng, kmax=1, imax=1, sosdeg=1, zonal=(2, 3), scale=0.0):
    """Adds to a certificate rooted blocks, sum-of-squares blocks and further two-point blocks (all zero or tiny), so that the
    adversary has every kind of block to play with."""
    sizes = obj["class_sizes"]
    C = len(sizes)
    has = lambda a, b: a != b or sizes[a] >= 2
    z = lambda rows, cols: {"e": 40, "m": [[int(rng.gauss(0, scale) * 2 ** 40) for _ in range(cols)] for _ in range(rows)]}
    for a in range(C):
        for k in range(kmax + 1):
            feats = [["g"]] if k == 0 else []
            for b in range(C):
                if has(a, b):
                    feats += [[b, i] for i in range(imax + 1)]
            obj["roots"].append({"a": a, "k": k, "feats": feats, "Y": z(len(feats), min(3, len(feats)))})
    for n in zonal:
        obj["zonal"].append({"n": n, "V": z(C, min(2, C))})
    for t in itertools.combinations_with_replacement(range(C), 3):
        if any(t.count(i) > sizes[i] for i in set(t)):
            continue
        blocks = [{"w": "one", "deg": sosdeg, "U": z(comb(sosdeg + 3, 3), 3)}]
        for w in ("lo0", "hi0", "lo1", "hi1", "lo2", "hi2", "det"):
            blocks.append({"w": w, "deg": 0, "U": z(1, 1)})
        obj["triples"].append({"t": list(t), "blocks": blocks})
    for p in obj["pairs"]:
        for c, sh in p["shares"].items():
            sh["c"] = sh["c"] + [0, 0, 0]
        for key in ("lo", "hi"):
            p["minor"][key]["m"] = [r + [0] for r in p["minor"][key]["m"]] + [[0] * (len(p["minor"][key]["m"][0]) + 1) for _ in range(2)]
    return obj


def all_rows(obj):
    out = []
    for p in obj["pairs"]:
        for sh in p["shares"].values():
            out.append((sh, "c", sh["e"], "share"))
        for mn in p["minor"].values():
            out.append((mn, "m", mn["e"], "minor"))
    for r in obj["roots"]:
        out.append((r["Y"], "m", r["Y"]["e"], "root"))
    for zz in obj["zonal"]:
        out.append((zz["V"], "m", zz["V"]["e"], "zonal"))
    for t in obj["triples"]:
        for b in t["blocks"]:
            out.append((b["U"], "m", b["U"]["e"], "sos"))
    return out


def bound(obj):
    return check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])


def climb(obj, true_min, seconds, rng, label):
    """(1+1) search on the integers of the file.  Returns the best bound; stops with a report if it exceeds true_min."""
    blocks = all_rows(obj)
    best = bound(obj)
    start = best
    t0 = time.time()
    steps = acc = 0
    sig = {id(b[0]): 1e-3 for b in blocks}
    while time.time() - t0 < seconds:
        steps += 1
        nb = rng.choice([1, 1, 2, 3])
        saved = []
        for _ in range(nb):
            mat, key, e, kind = rng.choice(blocks)
            rows = [mat["c"]] if key == "c" else mat["m"]
            old = [list(r) for r in rows]
            mode = rng.random()
            s = sig[id(mat)] * rng.choice([0.1, 1.0, 1.0, 10.0])
            if mode < 0.6:                               # a few entries
                for _ in range(rng.choice([1, 1, 2, 4])):
                    r = rng.choice(rows)
                    if r:
                        j = rng.randrange(len(r))
                        r[j] += int(rng.gauss(0, s) * 2 ** e)
            elif mode < 0.85:                            # all entries
                for r in rows:
                    for j in range(len(r)):
                        r[j] += int(rng.gauss(0, s) * 2 ** e)
            elif mode < 0.95:                            # scale the block
                f = rng.choice([Fraction(1, 2), Fraction(9, 10), Fraction(11, 10), 2, 10])
                for r in rows:
                    for j in range(len(r)):
                        r[j] = int(r[j] * f)
            else:                                        # a large random block
                for r in rows:
                    for j in range(len(r)):
                        r[j] = int(rng.gauss(0, rng.choice([0.01, 0.1, 1.0])) * 2 ** e)
            saved.append((mat, key, old))
        B = bound(obj)
        if B > best:
            best = B
            acc += 1
            for mat, key, old in saved:
                sig[id(mat)] = min(1.0, sig[id(mat)] * 1.5)
            if float(B) > true_min + 1e-9:
                print(f"  !!! {label}: after {steps} steps the checker certifies {float(B):.12f} > true minimum {true_min:.12f}: SOUNDNESS BUG")
                return best, steps, acc, True
        else:
            for mat, key, old in reversed(saved):
                if key == "c":
                    mat["c"][:] = old[0]
                else:
                    mat["m"][:] = old
                sig[id(mat)] = max(1e-9, sig[id(mat)] * 0.97)
    print(f"  {label}: {steps} steps, {acc} accepted: bound from {float(start):.12f} to {float(best):.12f}; true minimum {true_min:.12f}; "
          f"true minimum - bound = {true_min - float(best):+.3e}  ok")
    return best, steps, acc, False


def restricted_cell(sizes, rng, seed):
    """A cell with different intervals around a random configuration, and the least value found in it (upper bound of the true
    minimum) by the augmented Lagrangian from many starts."""
    N = sum(sizes)
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    r2 = random.Random(seed)
    X = rv_opt.free_minimum(N, r2, tries=2)[1]
    X = [[v + r2.gauss(0, 0.15) for v in p] for p in X]
    X = [[v / math.sqrt(sum(q * q for q in p)) for v in p] for p in X]
    pairs = {}
    C = len(sizes)
    for a in range(C):
        for b in range(a, C):
            ts = [sum(p * q for p, q in zip(X[i], X[j])) for i in range(N) for j in range(i + 1, N)
                  if tuple(sorted((cls[i], cls[j]))) == (a, b)]
            if not ts:
                continue
            lo = Fraction(math.floor((min(ts) - r2.uniform(0.02, 0.3)) * 100), 100)
            hi = min(Fraction(95, 100), Fraction(math.ceil((max(ts) + r2.uniform(0.02, 0.3)) * 100), 100))
            pairs[(a, b)] = (max(lo, Fraction(-1)), hi)
    cell = rv_opt.Cell(cls, {k: (float(lo), float(hi), []) for k, (lo, hi) in pairs.items()}, 1e-9)
    best = None
    for s in range(30):
        Xs = X if s == 0 else rv_opt.random_points(N, r2)
        Z, v, marg, en, viol = cell.solve(Xs)
        if marg >= 0 and (best is None or v < best):
            best = v
    return pairs, best


def trivial_cert(sizes, pairs):
    """Constant shares: K_ab = f(lo_ab), the least value of f on the interval (rounded down); B = sum_pairs N_ab f(lo_ab)."""
    C, N = len(sizes), sum(sizes)
    obj = {"format": "N16-typed-cert-1", "name": "rv-trivial", "N": N, "class_sizes": list(sizes), "pairs": [], "roots": [], "zonal": [], "triples": []}
    for (a, b), (lo, hi) in sorted(pairs.items()):
        s0 = Fraction(fl(sqrt_fl(2 - 2 * hi)), ONE)
        s1 = sqrt_fl(2 - 2 * lo)
        s1 = Fraction(-((-s1.numerator << E) // s1.denominator) + 1, ONE)
        h = fl(1 / (s1 * (N - 2)))                       # (N - 2) h <= 1 / s1 <= f(t) on the interval
        sh = {str(c): {"e": E, "c": [h]} for c in range(C) if sizes[c] - (c == a) - (c == b) > 0}
        # 1 - s K = (K / 2) [(1 - xi)(s1 - s0)] + (1 - K s1) with K = (N - 2) h:  sigma_hi = K (s1 - s0)/2 + (1 - K s1)/2,  sigma_lo = (1 - K s1)/2
        K = Fraction((N - 2) * h, ONE)
        rem = (1 - K * s1) / 2
        rnd = lambda q: (2 * q.numerator * ONE + q.denominator) // (2 * q.denominator)
        minor = {"lo": {"e": E, "m": [[rnd(sqrt_fl(rem))]]}, "hi": {"e": E, "m": [[rnd(sqrt_fl(K * (s1 - s0) / 2 + rem))]]}}
        obj["pairs"].append({"a": a, "b": b, "lo": rs(lo), "hi": rs(hi), "s0": rs(s0), "s1": rs(s1), "shares": sh, "minor": minor})
    return obj


CASES = [("free", [3]), ("free", [1, 2]), ("free", [1, 1, 1]), ("free", [4]), ("free", [2, 2]), ("free", [1, 3]), ("free", [1, 1, 2]),
         ("free", [5]), ("free", [2, 3]), ("box", [1, 1, 1]), ("box", [1, 2]), ("box", [1, 1, 1, 1]), ("box", [2, 2]), ("box", [1, 1, 3]),
         ("box", [1, 1, 1, 1, 1])]


def run_climb(seconds, seed, only=None):
    bad = 0
    for ci, (kind, sizes) in enumerate(CASES):
        if only is not None and ci != only:
            continue
        rng = random.Random(1000 * seed + ci)
        N = sum(sizes)
        if kind == "free":
            obj = two_point_cert(sizes)
            true = TRUE_MIN[N]
        else:
            pairs, true = restricted_cell(sizes, rng, 77 + ci)
            if true is None:
                print(f"  case {ci}: no configuration found in the cell, skipped")
                continue
            obj = trivial_cert(sizes, pairs)
        add_blocks(obj, rng, kmax=rng.choice([1, 2]), imax=rng.choice([1, 2]), sosdeg=1)
        best, steps, acc, bug = climb(obj, true, seconds, rng, f"case {ci} ({kind}, classes {sizes})")
        bad += bug
        json.dump(obj, open(os.path.join(HERE, "out", "tiny", f"climb-{ci}-seed{seed}.cert.json"), "w"))
    return bad


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "build"
    if mode == "build":
        sys.exit(1 if build() else 0)
    if mode == "resize":
        sys.exit(1 if resize() else 0)
    if mode == "perturb":
        sys.exit(1 if perturb(int(sys.argv[2]) if len(sys.argv) > 2 else 2000) else 0)
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 60.0
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    only = int(sys.argv[4]) if len(sys.argv) > 4 else None
    os.makedirs(os.path.join(HERE, "out", "tiny"), exist_ok=True)
    sys.exit(1 if run_climb(seconds, seed, only) else 0)
