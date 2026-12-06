#!/usr/bin/env python3
"""Reviewer's test 1: does check16.py compute the objects of STATEMENT.md, and does the algebra of the proof hold?

    python3 rv_identity.py CERT [--configs 3] [--points 4] [--nodes 0] [--seed 1] [--skipB]

A  (checker against statement)   the checker's polynomials P_T (check16.triple_poly) and K_ab (check16.pair_poly) are
                                 evaluated at random points of the boxes and compared with rv_lib's evaluation of the
                                 formulas of Section 3 (written independently, straight from the definitions).
B  (statement against geometry)  for random configurations X (inside the cell or not; the identity is polynomial)
        sum_pairs (K_ab + extra_ab)  =  sum_triples (P_T + sum w sigma) + sum_x sum_k W_k(x) - sum_a n_a r_a
                                        + [ sum_n sum_{x,y} C_{cl x, cl y} P_n(<x,y>) - sum_n z_n ]
   with W_k from tangent planes and complex numbers, the two-point double sum from the Legendre recurrence.  This is
   (1) + (2) + (c) of the proof, summed.  It is evaluated twice: with rv_lib's K, P_T and with the checker's.
C  (the number B)                with --nodes n > 0: c_T by Chebyshev interpolation of rv_lib's P_T at n nodes per variable,
                                 eps_ab by interpolation of the remainder r(xi), and B = sum N_T c_T - sum n_a r_a - sum z_n
                                 - sum N_ab eps_ab, all in floating point, against the checker's exact numbers.
"""
import argparse
from fractions import Fraction
import itertools
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))      # a mutant of the checker can be tested
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402


def fpoly3(P):
    return [(e, float(c)) for e, c in P.items()]


def ev3(Pf, x, y, z):
    px = [1.0]
    py = [1.0]
    pz = [1.0]
    m = max((max(e) for e, _ in Pf), default=0)
    for _ in range(m):
        px.append(px[-1] * x)
        py.append(py[-1] * y)
        pz.append(pz[-1] * z)
    # sorted summation of terms of both signs is not needed at the sizes that occur here
    return math.fsum(c * px[e[0]] * py[e[1]] * pz[e[2]] for e, c in Pf)


def ev1(p, x):
    return math.fsum(float(c) * x ** i for i, c in enumerate(p))


def ev3x(Pq, x, y, z):
    x, y, z = Fraction(x), Fraction(y), Fraction(z)
    m = max((max(e) for e, _ in Pq), default=0)
    px, py, pz = [Fraction(1)], [Fraction(1)], [Fraction(1)]
    for _ in range(m):
        px.append(px[-1] * x)
        py.append(py[-1] * y)
        pz.append(pz[-1] * z)
    return float(sum((c * px[e[0]] * py[e[1]] * pz[e[2]] for e, c in Pq), Fraction(0)))


def ev1x(p, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return float(acc)


def run(obj, label, rng, configs=3, points=4, nodes=0, ntypes=0, quiet=False, M=64, exact_eval=False):
    """Returns a dictionary of the largest discrepancies (relative where a scale is known)."""
    say = (lambda *x: None) if quiet else print
    t0 = time.time()
    fc = rv_lib.FC(obj)
    ct = check16.Cert(obj)
    res = check16.verify(ct)
    Bex = check16.as_fraction(res["bound"])
    say(f"{label}: N = {fc.N}, classes {fc.sizes}; checker's B = {float(Bex):.15f}   [{time.time() - t0:.1f} s]")
    assert fc.edges == ct.edges and fc.ttypes == ct.triples
    out = {"B": float(Bex)}
    PTc = {}

    def ptc(T):
        if T not in PTc:
            P = check16.triple_poly(ct, T)
            PTc[T] = [(e, check16.as_fraction(c) if not isinstance(c, int) else Fraction(c)) for e, c in P.items()] if exact_eval else fpoly3(P)
        return PTc[T]

    if exact_eval:
        # the checker's polynomials are evaluated exactly at the (binary) coordinates: no cancellation outside the boxes
        Kc = {e: [check16.as_fraction(c) for c in check16.pair_poly(ct, *e)] for e in ct.edges}
    else:
        Kc = {e: [float(c) for c in check16.pair_poly(ct, *e)] for e in ct.edges}
    ev3_ = ev3x if exact_eval else ev3
    ev1_ = ev1x if exact_eval else ev1

    # ---------------- A
    types = list(fc.ttypes)
    if ntypes and ntypes < len(types):
        types = rng.sample(types, ntypes)
    worstP = worstK = 0.0
    scaleP = scaleK = 0.0
    for T in types:
        pa, pb, pc = (fc.pair[rv_lib.edge(*e)] for e in ((T[0], T[1]), (T[0], T[2]), (T[1], T[2])))
        Pf = ptc(T)
        for _ in range(points):
            x, y, z = (rng.uniform(-1, 1) for _ in range(3))
            u = 0.5 * (pa["lo"] + pa["hi"]) + 0.5 * (pa["hi"] - pa["lo"]) * x
            v = 0.5 * (pb["lo"] + pb["hi"]) + 0.5 * (pb["hi"] - pb["lo"]) * y
            t = 0.5 * (pc["lo"] + pc["hi"]) + 0.5 * (pc["hi"] - pc["lo"]) * z
            mine = fc.PT(T, u, v, t)
            theirs = ev3_(Pf, fc.box(T[0], T[1], u), fc.box(T[0], T[2], v), fc.box(T[1], T[2], t))
            worstP = max(worstP, abs(mine - theirs))
            scaleP = max(scaleP, abs(mine))
    for e in fc.edges:
        pr = fc.pair[e]
        for _ in range(points):
            t = rng.uniform(pr["lo"], pr["hi"])
            mine = fc.K(e[0], e[1], t)
            theirs = ev1_(Kc[e], fc.box(e[0], e[1], t))
            worstK = max(worstK, abs(mine - theirs))
            scaleK = max(scaleK, abs(mine))
    out["A_P"] = worstP / max(scaleP, 1.0)
    out["A_K"] = worstK / max(scaleK, 1.0)
    say(f"A  {len(types)} triple types x {points} points: max |P_T(statement) - P_T(checker)| = {worstP:.3e} (values up to {scaleP:.3e});"
        f"  {len(fc.edges)} pair types: max |K(statement) - K(checker)| = {worstK:.3e} (values up to {scaleK:.3e})   [{time.time() - t0:.1f} s]")

    # ---------------- B
    N = fc.N
    out["B_mine"] = out["B_chk"] = 0.0
    out["zonal_min"] = float("inf")
    for trial in range(configs):
        X = rv_lib.random_points(N, rng)
        if trial % 2 == 1:
            # a configuration with all points in a cap, so that many inner products are large (another region of the boxes)
            X = rv_lib.normalize([[p[0] * 0.6, p[1] * 0.6, abs(p[2]) + 0.8] for p in X])
        G = rv_lib.gram(X)
        cls = fc.cls
        pair_mine = pair_chk = 0.0
        for i in range(N):
            for j in range(i + 1, N):
                e = rv_lib.edge(cls[i], cls[j])
                t = G[i][j]
                ex = fc.extra(e[0], e[1], t)
                pair_mine += fc.K(e[0], e[1], t) + ex
                pair_chk += ev1_(Kc[e], fc.box(e[0], e[1], t)) + ex
        tri_mine = tri_chk = sos = 0.0
        for tri in itertools.combinations(range(N), 3):
            i, j, k = sorted(tri, key=lambda q: cls[q])
            T = (cls[i], cls[j], cls[k])
            u, v, t = G[i][j], G[i][k], G[j][k]
            s = fc.sos(T, u, v, t)
            sos += s
            tri_mine += fc.lhs2(T, u, v, t) - s
            tri_chk += ev3_(ptc(T), fc.box(T[0], T[1], u), fc.box(T[0], T[2], v), fc.box(T[1], T[2], t))
        W = fc.W(X)
        rd = sum(fc.sizes[c] * fc.r_diag(c) for c in range(fc.C))
        zd, zt = fc.zonal_double(X), fc.zonal_trace()
        rhs_mine = tri_mine + sos + W - rd + zd - zt
        rhs_chk = tri_chk + sos + W - rd + zd - zt
        sc = max(abs(pair_mine), abs(tri_mine), abs(sos), abs(W), abs(zd), 1.0)
        out["B_mine"] = max(out["B_mine"], abs(pair_mine - rhs_mine) / sc)
        out["B_chk"] = max(out["B_chk"], abs(pair_chk - rhs_chk) / sc)
        out["zonal_min"] = min(out["zonal_min"], zd / max(1.0, zt))
        say(f"B  configuration {trial}: pair side {pair_mine:+.12e} (checker's K: {pair_chk:+.12e}); triple side {rhs_mine:+.12e} "
            f"(checker's P_T: {rhs_chk:+.12e}); relative differences {abs(pair_mine - rhs_mine) / sc:.2e}, {abs(pair_chk - rhs_chk) / sc:.2e}; "
            f"parts: sos {sos:.6e} W {W:.6e} two-point double sum {zd:.6e} (>= 0: {zd >= -1e-9 * max(1.0, zt)}) trace {zt:.6e}   [{time.time() - t0:.1f} s]")

    # ---------------- C
    if nodes:
        n = nodes
        tsum = 0.0
        worst_c = worst_top = 0.0
        scale_c = 1.0
        chk = {t: (cnt, float(cT), float(l1)) for t, cnt, cT, l1 in res["per_type"]}
        for T in types:
            cT, l1, top = fc.cT_float(T, n)
            tsum += fc.ntriples(T) * cT
            worst_c = max(worst_c, abs(cT - chk[T][1]))
            scale_c = max(scale_c, abs(chk[T][1]))
            worst_top = max(worst_top, top)
            assert fc.ntriples(T) == chk[T][0]
        rsum = sum(fc.sizes[c] * fc.r_diag(c) for c in range(fc.C))
        zsum = fc.zonal_trace()
        msum = 0.0
        worst_e = worst_tail = 0.0
        scale_e = 1.0
        chkp = {e: (cnt, float(eps), float(rmin)) for e, cnt, eps, rmin in res["per_pair"]}
        for e in fc.edges:
            eps, rmin, tail = fc.eps_float(e[0], e[1], M)
            msum += fc.npairs(*e) * eps
            worst_e = max(worst_e, abs(eps - chkp[e][1]))
            scale_e = max(scale_e, abs(chkp[e][1]))
            worst_tail = max(worst_tail, tail)
            assert fc.npairs(*e) == chkp[e][0]
        out["C_c"] = worst_c / scale_c
        out["C_top"] = worst_top / scale_c
        out["C_eps"] = worst_e / scale_e
        out["C_tail"] = worst_tail / scale_e
        out["C_r"] = abs(rsum - float(res["root_sum"])) / max(1.0, abs(rsum))
        out["C_z"] = abs(zsum - float(res["zonal_sum"])) / max(1.0, abs(zsum))
        say(f"C  {len(types)} triple types at {n} nodes: max |c_T - checker's c_T| = {worst_c:.3e}; largest coefficient with an index {n - 1}: {worst_top:.3e}")
        say(f"   eps: max |eps - checker's eps| = {worst_e:.3e}; largest coefficient in the top quarter of {M}: {worst_tail:.3e}")
        say(f"   rooted diagonal {rsum:.15f} (checker {float(res['root_sum']):.15f});  two-point trace {zsum:.15f} (checker {float(res['zonal_sum']):.15f});"
            f"  minorant {msum:.3e} (checker {float(res['minor_sum']):.3e})")
        if len(types) == len(fc.ttypes):
            Bf = tsum - rsum - zsum - msum
            out["C_B"] = abs(Bf - float(Bex)) / max(1.0, abs(float(Bex)))
            say(f"   B recomputed in floating point: {Bf:.13f};  checker: {float(Bex):.13f};  difference {Bf - float(Bex):+.3e}   [{time.time() - t0:.1f} s]")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--configs", type=int, default=3)
    ap.add_argument("--points", type=int, default=4)
    ap.add_argument("--nodes", type=int, default=0)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--types", type=int, default=0, help="for A and C: use only this many triple types (0 = all)")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    run(rv_lib.load_json(a.cert), a.cert, rng, a.configs, a.points, a.nodes, a.types)


if __name__ == "__main__":
    main()
