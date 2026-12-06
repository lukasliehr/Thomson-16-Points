"""Tests of check16.py.  They are evidence that the checker computes what STATEMENT.md says; they are not part of a proof.
Needs numpy (and, for `soundness` and `fuzz`, the solver of tby.py).

    python selftest16.py identity [SEEDS=6]    random certificates and random configurations: the polynomials of the checker
                                               against an evaluation from the geometry
    python selftest16.py soundness [SEEDS=4]   small random cells: solve, repair, round, check; the energies of sampled
                                               configurations of the cell must lie above the certified bound
    python selftest16.py fuzz [SEEDS=2]        the same cells with damaged certificates: every bound that the checker
                                               computes must stay below the value at the centre; malformed files must be refused

identity.  For ANY configuration (in the cell or not) and any certificate,
    sum_pairs [K_ab + extra_ab - 2 sum_n C_ab P_n](t_xy)  =  sum_triples [P_T + sum w sigma] + sum_x sum_k W_k(x) - sum_a n_a rho^T F rho,
where W_k(x) is the rooted form computed from the tangent plane of x.  K_ab and P_T are taken from the checker, everything
else is computed here in floating point directly from the entries of the file.
"""
import io
import itertools
import json
import os
import sys
import tempfile
from fractions import Fraction as Fr

import numpy as np

import certlib
import check16


def cheb_vals(n, x):
    T = [1.0, x]
    for j in range(2, n + 1):
        T.append(2 * x * T[-1] - T[-2])
    return T[:n + 1]


def legendre_vals(n, t):
    P = [1.0, t]
    for k in range(1, n):
        P.append(((2 * k + 1) * t * P[k] - k * P[k - 1]) / (k + 1))
    return P[:n + 1]


def upoly(p, x):
    return sum(float(c) * x ** i for i, c in enumerate(p))


def ppoly(P, x, y, z):
    return sum(float(c) * x ** e[0] * y ** e[1] * z ** e[2] for e, c in P.items())


def random_points(N, rng):
    X = rng.standard_normal((N, 3))
    return X / np.linalg.norm(X, axis=1)[:, None]


def cell_around(X, cls, sizes, delta, rng=None):
    """pair_bounds (strings) of the smallest cell with margins delta that contains the configuration."""
    C = len(sizes)
    G = X @ X.T
    pb = {}
    for a, b in itertools.combinations_with_replacement(range(C), 2):
        vals = [G[i, j] for i in range(len(X)) for j in range(len(X)) if i != j and cls[i] == a and cls[j] == b]
        if not vals:
            continue
        lo, hi = max(min(vals) - delta, -1.0), min(max(vals) + delta, 0.95)
        pb[f"{a},{b}"] = [str(Fr(lo).limit_denominator(1000)), str(Fr(hi).limit_denominator(1000))]
    return pb


def load_cert(path):
    raw = open(path, "rb").read()
    import gzip
    data = gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw
    obj = json.loads(data)
    return obj, check16.Cert(obj)


def box(pr, t):
    return float((2 * t - float(pr["lo"]) - float(pr["hi"])) / (float(pr["hi"]) - float(pr["lo"])))


# ---------------------------------------------------------------------------------------------- identity
def random_floatcert(sizes, D, L, rng, X, cls):
    C, N = len(sizes), sum(sizes)
    d = D // 2
    Dm = max(D, L)
    pb = cell_around(X, cls, sizes, 0.05)
    edges = [(a, b) for a in range(C) for b in range(a, C) if a != b or sizes[a] >= 2]
    has = lambda a, b: a != b or sizes[a] >= 2
    fc = dict(name="random", N=N, sizes=list(sizes), pairs={}, roots={}, zonal={}, triples={})
    for (a, b) in edges:
        lo, hi = (Fr(x) for x in pb[f"{a},{b}"])
        extra = [Fr(int(rng.integers(-50, 50)), 100) for _ in range(3)] if rng.random() < 0.5 else []
        pr = dict(lo=lo, hi=hi, extra=extra, s0=certlib.isqrt_frac(2 - 2 * hi, 40, False), s1=certlib.isqrt_frac(2 - 2 * lo, 40, True),
                  shares={}, minor={})
        for c in range(C):
            if sizes[c] - (c == a) - (c == b) > 0:
                pr["shares"][c] = rng.standard_normal(D + 1)
        for key in ("lo", "hi"):
            pr["minor"][key] = 0.3 * rng.standard_normal((Dm + 1, int(rng.integers(1, Dm + 2))))
        fc["pairs"][(a, b)] = pr
    for a in range(C):
        for k in range(d + 1):
            feats = [("g", 0)] if k == 0 else []
            for b in range(C):
                if has(a, b):
                    feats += [(b, i) for i in range(1 if k == 0 else 0, d - k + 1)]
            if feats:
                fc["roots"][(a, k)] = dict(feats=feats, Y=0.5 * rng.standard_normal((len(feats), int(rng.integers(1, len(feats) + 1)))))
    for n in range(1, L + 1):
        fc["zonal"][n] = 0.3 * rng.standard_normal((C, int(rng.integers(1, C + 1))))
    for t in itertools.combinations_with_replacement(range(C), 3):
        if any(t.count(i) > sizes[i] for i in set(t)):
            continue
        blocks = []
        for w, deg in [("one", d)] + [(f"{s}{q}", d - 1) for q in range(3) for s in ("lo", "hi")] + [("det", d - 2)]:
            n = len(check16.mexps(deg))
            blocks.append((w, deg, 0.3 * rng.standard_normal((n, int(rng.integers(1, n + 1))))))
        fc["triples"][t] = blocks
    return fc


def identity(seed):
    rng = np.random.default_rng(seed)
    sizes = [[1, 2, 3], [1, 1, 2, 3], [2, 2, 2], [1, 1, 1, 3], [4, 1, 2], [1, 1, 1, 1, 1]][seed % 6]
    D = 4 if seed % 2 == 0 else 6
    L = [0, 5, 9][seed % 3]
    C, N = len(sizes), sum(sizes)
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    X = random_points(N, rng)
    G = X @ X.T
    fc = random_floatcert(sizes, D, L, rng, X, cls)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "c.json")
        certlib.write_cert(fc, path, bits=36)
        obj, ct = load_cert(path)
    dy = lambda o: np.array(o["m"], float) / 2.0 ** o["e"] if o["m"] and o["m"][0] else np.zeros((len(o["m"]), 0))
    edge = lambda a, b: (a, b) if a <= b else (b, a)
    prs = ct.pair
    # ---- A: pair side, with K from the checker
    A = 0.0
    Kpol = {e: check16.pair_poly(ct, *e) for e in ct.edges}
    zon = {z["n"]: dy(z["V"]) for z in obj["zonal"]}
    zdirect = float("inf")
    for i, j in itertools.combinations(range(N), 2):
        e = edge(cls[i], cls[j])
        t = G[i, j]
        A += upoly(Kpol[e], box(prs[e], t)) + upoly(prs[e]["extra"], t)
        for n, V in zon.items():
            A -= 2.0 * float(V[e[0]] @ V[e[1]]) * legendre_vals(n, t)[n]
    for n, V in zon.items():                             # the double sum of Lemma 8, coincidences included, must be >= 0
        Cn = V @ V.T
        tot = sum(Cn[cls[i], cls[j]] * legendre_vals(n, min(1.0, G[i, j]))[n] for i in range(N) for j in range(N))
        zdirect = min(zdirect, tot)
    # ---- B: triple side with P_T from the checker and the sums of squares, the rooted forms from the geometry
    B = 0.0
    sos = {tuple(rec["t"]): rec["blocks"] for rec in obj["triples"]}
    worst_c = float("inf")
    for tri in itertools.combinations(range(N), 3):
        i, j, k = sorted(tri, key=lambda q: cls[q])
        T = (cls[i], cls[j], cls[k])
        P = check16.triple_poly(ct, T)
        cT, _ = check16.lower_bound_box(P)
        es = [edge(T[0], T[1]), edge(T[0], T[2]), edge(T[1], T[2])]
        uvt = (G[i, j], G[i, k], G[j, k])
        x, y, z = (box(prs[e], w) for e, w in zip(es, uvt))
        B += ppoly(P, x, y, z)
        for q in range(4):                               # P_T >= c_T on the box
            pt = rng.uniform(-1, 1, 3)
            worst_c = min(worst_c, ppoly(P, *pt) - float(cT))
        Tx, Ty, Tz = cheb_vals(8, x), cheb_vals(8, y), cheb_vals(8, z)
        for bl in sos[T]:
            U = dy(bl["U"])
            bas = np.array([Tx[a] * Ty[b] * Tz[c] for (a, b, c) in check16.mexps(bl["deg"])])
            sig = float(np.sum((bas @ U) ** 2))
            w = bl["w"]
            wv = 1.0 if w == "one" else (1 + 2 * uvt[0] * uvt[1] * uvt[2] - sum(q * q for q in uvt)) if w == "det" else \
                (1 + (x, y, z)[int(w[2])] if w[:2] == "lo" else 1 - (x, y, z)[int(w[2])])
            B += wv * sig
    roots = {(r["a"], r["k"]): r for r in obj["roots"]}
    for xi in range(N):
        a = cls[xi]
        e1 = np.cross(X[xi], [1.0, 0.3, -0.2]); e1 /= np.linalg.norm(e1)
        e2 = np.cross(X[xi], e1)
        for (ra, k), r in roots.items():
            if ra != a:
                continue
            Y = dy(r["Y"])
            w = np.zeros(len(r["feats"]), complex)
            for f, ft in enumerate(r["feats"]):
                if ft == ["g"]:
                    w[f] += 1.0
            for yi in range(N):
                if yi == xi:
                    continue
                b = cls[yi]
                zeta = (X[yi] @ e1 + 1j * (X[yi] @ e2)) ** k
                Tb = cheb_vals(8, box(prs[edge(a, b)], G[xi, yi]))
                for f, ft in enumerate(r["feats"]):
                    if ft == ["g"]:
                        w[f] += zeta
                    elif ft[0] == b:
                        w[f] += Tb[ft[1]] * zeta
            B += float(np.sum((w.real @ Y) ** 2) + np.sum((w.imag @ Y) ** 2))
            if k == 0:
                rho = np.array([1.0 if ft == ["g"] else 0.0 for ft in r["feats"]])
                B -= float(np.sum((rho @ Y) ** 2))
    # ---- minorant: the remainder bound and the conclusion K - eps <= f on the interval
    worst_r, worst_f = float("inf"), float("inf")
    for rec in obj["pairs"]:
        e = (rec["a"], rec["b"])
        pr = prs[e]
        eps, rmin = check16.minorant_loss(ct, e[0], e[1], Kpol[e])
        s0, s1 = float(pr["s0"]), float(pr["s1"])
        for s in rng.uniform(s0, s1, 6):
            xi_ = (2 * s - s0 - s1) / (s1 - s0)
            Tv = np.array(cheb_vals(40, xi_))
            val = 1 - s * upoly(Kpol[e], box(pr, 1 - s * s / 2))
            for key, sign in (("lo", 1), ("hi", -1)):
                V = dy(rec["minor"][key])
                val -= (1 + sign * xi_) * float(np.sum((Tv[:len(V)] @ V) ** 2))
            worst_r = min(worst_r, val - float(rmin))
        for t in np.linspace(float(pr["lo"]), float(pr["hi"]), 9):
            worst_f = min(worst_f, (2 - 2 * t) ** -0.5 - (upoly(Kpol[e], box(pr, t)) - float(eps)))
    scale = max(abs(A), abs(B), 1.0)
    ok = abs(A - B) <= 1e-9 * scale and worst_c >= -1e-9 * scale and worst_r >= -1e-7 and worst_f >= -1e-7 and zdirect >= -1e-9 * scale
    print(f"identity seed {seed}: sizes {sizes}, D = {D}, two-point degree {L}: pair side {A:+.9e}, triple side {B:+.9e}, "
          f"relative difference {abs(A - B) / scale:.1e}; min(P_T - c_T) {worst_c:+.1e}; min(remainder - r_min) {worst_r:+.1e}; "
          f"min(f - K + eps) {worst_f:+.1e}; two-point double sum {zdirect:+.1e}  {'ok' if ok else 'FAILED'}")
    return ok


# ---------------------------------------------------------------------------------------------- soundness, fuzz
def small_cell(seed):
    rng = np.random.default_rng(1000 + seed)
    sizes = [[1, 1, 1, 3], [1, 2, 2, 2], [1, 1, 1, 1, 1, 1], [1, 1, 5], [2, 2, 3]][seed % 5]
    N = sum(sizes)
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    # a centre whose points are not close to each other: a few steps of repulsion
    X = random_points(N, rng)
    for _ in range(300):
        Gd = X[:, None, :] - X[None, :, :]
        r = np.linalg.norm(Gd, axis=2) + np.eye(N)
        F = (Gd / r[:, :, None] ** 3).sum(1)
        X = X + 0.02 * F
        X /= np.linalg.norm(X, axis=1)[:, None]
    delta = [0.05, 0.1, 0.03][seed % 3]
    cfg = {"N": N, "name": f"small-{seed}", "D": 4, "class_sizes": sizes, "pair_bounds": cell_around(X, cls, sizes, delta),
           "zonal": 6 if seed % 2 == 0 else 0, "minor_deg": 6 if seed % 2 == 0 else 4}
    if seed % 3 == 1:                                    # a penalized cell
        G = X @ X.T
        C = len(sizes)
        cfg["pair_extra"] = {k: [-0.01 * 0.2 ** 2, 2 * 0.01 * 0.2, -0.01] for k in cfg["pair_bounds"]}
    return cfg, X, cls


def value(cfg_pairs, ct, X, cls):
    """sum of f + extra over the pairs, and whether the configuration lies in the cell."""
    G = X @ X.T
    tot, inside = 0.0, True
    for i, j in itertools.combinations(range(len(X)), 2):
        e = (cls[i], cls[j]) if cls[i] <= cls[j] else (cls[j], cls[i])
        pr = ct.pair[e]
        t = G[i, j]
        inside &= float(pr["lo"]) <= t <= float(pr["hi"])
        tot += (2 - 2 * t) ** -0.5 + upoly(pr["extra"], t)
    return tot, inside


def make_small(seed, tmp):
    import mkcert
    import tby
    cfg, X, cls = small_cell(seed)
    rec0, m, sol = tby.run(cfg, "clarabel", 1, 1e-9, 200, False, None)
    Ys = certlib.factors_from_solution(m, sol["vpsd"])
    Ys, vfree, hist = mkcert.model_refine(m, Ys, sol["vfree"], 3, log=lambda *x: None)
    fc = certlib.floatcert(m, cfg, certlib.shares_of(m, vfree), Ys)
    path = os.path.join(tmp, f"small-{seed}.json")
    certlib.write_cert(fc, path, 60)
    return cfg, X, cls, path, rec0, hist


def soundness(seed):
    rng = np.random.default_rng(2000 + seed)
    with tempfile.TemporaryDirectory() as tmp:
        cfg, X, cls, path, rec0, hist = make_small(seed, tmp)
        obj, ct = load_cert(path)
        res = check16.verify(ct)
    B = float(check16.as_fraction(res["bound"]))
    v0, in0 = value(cfg, ct, X, cls)
    best, nin = v0, 0
    for trial in range(4000):
        Z = X + rng.uniform(0.0, 0.08) * rng.standard_normal(X.shape)
        Z /= np.linalg.norm(Z, axis=1)[:, None]
        v, inside = value(cfg, ct, Z, cls)
        if inside:
            nin += 1
            best = min(best, v)
    ok = in0 and best >= B - 1e-9 and abs(B - hist[-1]["objective"]) < 1e-8
    print(f"soundness seed {seed}: sizes {cfg['class_sizes']}, two-point degree {cfg['zonal']}, penalized {'pair_extra' in cfg}: "
          f"solver {rec0['status']} {rec0['bound']:.9f}, after repair {hist[-1]['objective']:.9f}, certified B = {B:.9f}; "
          f"value at the centre {v0:.9f}, least value of {nin} sampled configurations of the cell {best:.9f}  {'ok' if ok else 'FAILED'}")
    return ok


def fuzz(seed):
    rng = np.random.default_rng(3000 + seed)
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        cfg, X, cls, path, rec0, hist = make_small(seed, tmp)
        obj, ct = load_cert(path)
        v0, in0 = value(cfg, ct, X, cls)
        B0 = float(check16.as_fraction(check16.verify(ct)["bound"]))
        # every integer of the file is a candidate for damage
        slots = []
        for pr in obj["pairs"]:
            slots += [pr["shares"][c]["c"] for c in pr["shares"]] + [row for key in pr["minor"] for row in pr["minor"][key]["m"]]
        slots += [row for r in obj["roots"] for row in r["Y"]["m"]] + [row for z in obj["zonal"] for row in z["V"]["m"]]
        slots += [row for t in obj["triples"] for bl in t["blocks"] for row in bl["U"]["m"]]
        slots = [s for s in slots if s]
        above, highest = 0, -np.inf
        ntry = 60
        for trial in range(ntry):
            saved = []
            for _ in range(int(rng.integers(1, 6))):
                row = slots[int(rng.integers(len(slots)))]
                j = int(rng.integers(len(row)))
                saved.append((row, j, row[j]))
                mode = int(rng.integers(4))
                row[j] = [-row[j], row[j] * int(rng.integers(2, 1000)), row[j] + int(rng.integers(-2 ** 58, 2 ** 58)), 0][mode]
            Bf = float(check16.as_fraction(check16.verify(check16.Cert(obj))["bound"]))
            highest = max(highest, Bf)
            above += Bf > v0 + 1e-9
            for row, j, old in reversed(saved):
                row[j] = old
        ok &= above == 0 and in0
        # malformed files
        bad = 0
        tests = []
        o = json.loads(json.dumps(obj)); o["pairs"].pop(); tests.append(o)
        o = json.loads(json.dumps(obj)); o["pairs"][0]["hi"] = "3/2"; tests.append(o)
        o = json.loads(json.dumps(obj)); o["pairs"][0]["s0"] = o["pairs"][0]["s1"]; tests.append(o)
        o = json.loads(json.dumps(obj)); o["pairs"][0]["s1"] = "1/1000"; tests.append(o)
        o = json.loads(json.dumps(obj)); o["roots"].append(o["roots"][0]); tests.append(o)
        o = json.loads(json.dumps(obj)); o["roots"][0]["Y"]["m"][0][0] = 0.5; tests.append(o)
        o = json.loads(json.dumps(obj)); o["roots"][0]["Y"]["m"].pop(); tests.append(o)
        o = json.loads(json.dumps(obj)); o["triples"][0]["blocks"][0]["w"] = "cut0"; tests.append(o)
        o = json.loads(json.dumps(obj)); o["triples"][0]["t"] = [0, 0, 0] if cfg["class_sizes"][0] < 3 else [9, 9, 9]; tests.append(o)
        o = json.loads(json.dumps(obj)); o["class_sizes"][0] += 1; tests.append(o)
        o = json.loads(json.dumps(obj)); o["format"] = "other"; tests.append(o)
        o = json.loads(json.dumps(obj)); o["roots"][1]["feats"][0] = ["g"]; tests.append(o)
        for o in tests:
            try:
                check16.Cert(o)
            except check16.Reject:
                bad += 1
        ok &= bad == len(tests)
    print(f"fuzz seed {seed}: sizes {cfg['class_sizes']}: certified B = {B0:.9f}, value at the centre {v0:.9f}; {ntry} damaged certificates: "
          f"highest bound {highest:.6f}, {above} above the value at the centre; {bad} of {len(tests)} malformed files refused  {'ok' if ok else 'FAILED'}")
    return ok


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "identity"
    n = int(sys.argv[2]) if len(sys.argv) > 2 else {"identity": 6, "soundness": 4, "fuzz": 2}[mode]
    check16.use_gmpy2()
    fn = {"identity": identity, "soundness": soundness, "fuzz": fuzz}[mode]
    res = [fn(s) for s in range(n)]
    print(f"{mode}: {sum(res)} of {len(res)} passed")
    sys.exit(0 if all(res) else 1)
