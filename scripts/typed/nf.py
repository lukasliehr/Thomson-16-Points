"""The normal form of a typed three-point certificate on the two-sphere, from a floating-point solution of
`sdp/tbx.py`, and its check by the reference of the checkers (`cert/ref.py`).

    python cert/nf.py CONFIG.json SOLUTION.npz [--target P/Q] [--bits 40] [--root-bits 46] [--share-bits 44]
                      [--box-bits 8] [--eps-bits 30] > record.json

A normal form consists of integers, and it is valid whatever these integers are: its bound is what the checker
computes from them. The program rounds the solution (floating point) and then computes the exact part with the
reference of the checker: the packed residual of a triple type gives its Chebyshev numbers and its constant.
Nothing here is a proof; the proof is the acceptance by the Lean kernel together with the theorems of soundness.

The model of the solution (`N11/numerics/tb2.py`, `sdp/tbx.py`), in the terms of the normal form:

* classes `0, ..., C - 1` with the sizes `class_sizes`; the normal form has one more index class `Q = C`, empty,
  for the root of a rooted block (`q = C + 1`);
* a pair type `a <= b` has an interval `[lo, hi]` (rational), a pair polynomial `K` (the polynomial `H` of the
  solution plus the polynomial `pair_extra`) and, for every third class `c` with further points, a share;
  the share of the largest such class is defined by the share equation;
* the rooted block of the class `a` and of `k` has the features `g` (for `k = 0`: the constant, and the root)
  and `(b, i)`: the Chebyshev polynomial `T_i` of the box coordinate of the pair type `(a, b)` over a scale. In
  the normal form its indices are `(b, i)` with the feature `u^i`, `b <= Q`, and the block is `Y Y^T / 4^sF`;
* a triple type has the weights `1`, `u - lo`, `hi - u` for its three variables, and the Gram determinant; each
  carries a sum of squares of polynomials in the coordinates `x, y, z` of the dyadic boxes, given by an upper
  triangular integer factor.

The potential: `pen = -pair_extra` is replaced by the exact polynomial `c (t - tau)^2` with a rational `c` and
dyadic `tau` (`--pen-c`, `--tau-bits`); the sign condition of a pair type is `K + pen <= (2 - 2 t)^(-1/2)` on
its interval, and the pair polynomial is lowered by `2^(-eps-bits)` so that the condition holds strictly.
"""
import argparse
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import lcm

import numpy as np
import scipy.linalg as sla

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
for p in (ROOT, os.path.join(ROOT, "N11", "numerics"), os.path.join(HERE, "..", "sdp"), HERE):
    if p not in sys.path:
        sys.path.insert(0, p)

from certgen import s3n9_box as B            # noqa: E402
from certgen import s3n9_leaves as L         # noqa: E402
from certgen import unipos as U              # noqa: E402
from certgen import wsos as K                # noqa: E402
import ref as R2                             # noqa: E402

PAIRS = ((0, 1), (0, 2), (1, 2))
VARS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


# ----- polynomials in one variable with rational coefficients ---------------------------------------

def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def padd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fr(0)) + s * (b[i] if i < len(b) else Fr(0)) for i in range(n)]


def cheb_mono(lo, hi, n):
    """`T_0, ..., T_n` of the box coordinate `(2 u - lo - hi) / (hi - lo)` as polynomials in `u` (lists of fractions)."""
    lin = [-(lo + hi) / (hi - lo), Fr(2) / (hi - lo)]
    T = [[Fr(1)], lin]
    for j in range(2, n + 1):
        T.append(padd([2 * x for x in pmul(lin, T[j - 1])], T[j - 2], -1))
    return T[:n + 1]


def to_mono(coefs, T, n):
    """The polynomial `sum_j coefs[j] T_j` in the monomials of `u`: `n + 1` fractions. `coefs` are floats."""
    out = [Fr(0)] * (n + 1)
    for j, c in enumerate(coefs):
        if c != 0.0:
            cf = Fr(float(c))
            for i, x in enumerate(T[j]):
                out[i] += cf * x
    return out


def rnd(x, s):
    """The integer nearest to `x * 2^s` for a fraction `x`."""
    y = x * (1 << s)
    return (2 * y.numerator + y.denominator) // (2 * y.denominator)


def ival(lo, hi):
    return K.Ival(max(lo.numerator, 0), max(-lo.numerator, 0), lo.denominator,
                  max(hi.numerator, 0), max(-hi.numerator, 0), hi.denominator)


# ----- factors ------------------------------------------------------------------------------------------

def psd_factor(Mx, drop=1e-18):
    """A matrix `Bf` with `Bf Bf^T` the part of the symmetric matrix `Mx` that belongs to its eigenvalues above
    `drop` times the largest one."""
    w, V = np.linalg.eigh((Mx + Mx.T) / 2)
    keep = w > max(w.max(), 0.0) * drop
    return V[:, keep] * np.sqrt(w[keep])


def upper_tri(Bf):
    """An upper triangular square matrix `Uf` with `Uf Uf^T = Bf Bf^T` (RQ decomposition)."""
    n = Bf.shape[0]
    if Bf.shape[1] < n:
        Bf = np.hstack([Bf, np.zeros((n, n - Bf.shape[1]))])
    Rm = sla.rq(Bf, mode="r")
    return Rm[:, -n:]


def to_int(x, s):
    """`round(x * 2^s)` for a float, exactly."""
    return rnd(Fr(float(x)), s) if s >= 0 else rnd(Fr(float(x)) / (1 << -s), 0)


def scale_of(big, bits, smax):
    """The largest `s <= smax` with `big * 2^s < 2^(bits - 1) - 1`."""
    if big == 0.0:
        return min(smax, 0)
    s = bits - 2 - int(np.ceil(np.log2(big)))
    return min(s, smax)


# ----- the conversion ---------------------------------------------------------------------------------------

def convert(cfg, m, vfree, vpsd, bits=40, root_bits=46, share_bits=44, box_bits=8, eps_bits=30, pen_c=None, tau_bits=24,
            log=None, root_drop=1e-18):
    """The form of a certificate: a dictionary with the integers of the normal form.

    `m` is the model (`tbx.ModelX`) of the configuration `cfg`, `vfree`, `vpsd` its solution."""
    t0 = time.time()
    D, d, C = m.D, m.d, m.C
    q, Q = C + 1, C
    n = list(m.sizes) + [0]
    mb = box_bits
    mats = m.mats(vpsd)
    edges = list(m.edges)
    bnd = {e: tuple(Fr(x) for x in cfg["pair_bounds"]["%d,%d" % e]) for e in edges}
    Tm = {e: cheb_mono(bnd[e][0], bnd[e][1], D) for e in edges}
    Tf = {e: np.array([[float(x) for x in (Tm[e][j] + [Fr(0)] * (D + 1))[:D + 1]] for j in range(D + 1)]) for e in edges}
    # ---- the potential: pen = c (t - tau)^2 for the pair types with a polynomial `pair_extra`
    pen = {}
    for e in edges:
        pol = m.xinfo["extra"].get(e)
        if pol is None:
            pen[e] = None
            continue
        assert len(pol) == 3 and pol[2] < 0, "pair_extra is not of the form -c (t - tau)^2"
        c = Fr(pen_c) if pen_c is not None else Fr(-pol[2]).limit_denominator(10 ** 6)
        tau = Fr(rnd(Fr(float(pol[1])) / (2 * Fr(float(-pol[2]))), tau_bits), 1 << tau_bits)
        pen[e] = (c, tau)
    # ---- pair polynomials and shares: dyadic coefficients in the monomials of u
    sP = share_bits
    eps = 1 if eps_bits is None else max(1, 1 << max(sP - eps_bits, 0))            # the pair polynomial is lowered by eps / 2^sP
    Kpoly, shares, last = {}, {}, {}
    for (a, b) in edges:
        off, size = m.free[f"H_{a}_{b}"]
        h = to_mono(vfree[off:off + size], Tm[(a, b)], D)
        if pen[(a, b)] is not None:
            c, tau = pen[(a, b)]
            h = padd(h, [c * tau * tau, -2 * c * tau, c], -1)                         # K = H - pen
        hi_ = [rnd(x, sP) for x in h]
        hi_[0] -= eps
        Kpoly[(a, b)] = hi_
        av = m.avail(a, b)
        last[(a, b)] = av[-1][0]
        for c_, mc in av[:-1]:
            off, size = m.free[f"p_{a}_{b}_{c_}"]
            co = np.concatenate([[0.0], vfree[off:off + size]]) if size == D else vfree[off:off + size]
            shares[(a, b, c_)] = [rnd(x, sP) for x in to_mono(co, Tm[(a, b)], D)]
    # ---- the rooted blocks: Y (N x r) with F' = Y Y^T / 4^sF in the features u^i of the classes 0, ..., Q
    Yf = {}
    for a in range(C):
        for k in range(d + 1):
            nk = d - k
            N = q * (nk + 1)
            blk = m.Fblk[a][k]
            if blk is None:
                Yf[a, k] = np.zeros((N, 0))
                continue
            Lf = psd_factor(mats[blk["name"]], root_drop)
            Rt = np.zeros((blk["n"], N))
            for idx, (bb, i) in enumerate(blk["feats"]):
                if bb == "g":
                    for b in range(C):
                        if m.has(a, b):
                            Rt[idx, b * (nk + 1)] = 1.0                               # the constant of every class
                    Rt[idx, Q * (nk + 1)] = 1.0                                       # the root
                else:
                    e = (min(a, bb), max(a, bb))
                    Rt[idx, bb * (nk + 1):bb * (nk + 1) + nk + 1] = Tf[e][i][:nk + 1] / m.fscale(a, bb, k)
                    assert np.all(Tf[e][i][nk + 1:] == 0.0)
            Yf[a, k] = Rt.T @ Lf
    big = max((float(np.max(np.abs(y))) for y in Yf.values() if y.size), default=0.0)
    sF = scale_of(big, root_bits, 10 ** 6)
    Y = {key: [[to_int(x, sF) for x in row] for row in y] for key, y in Yf.items()}
    for key, Ym in Y.items():                                                         # drop the columns that vanish
        r = len(Ym[0]) if Ym else 0
        keep = [x for x in range(r) if any(Ym[i][x] for i in range(len(Ym)))]
        Y[key] = [[row[x] for x in keep] for row in Ym]
    A0 = max(sP, 2 * sF)
    Kb = mb * D + A0
    k1, k2, slots = B.layout(D)
    mons = {dl: B.monomials(dl, k1, k2) for dl in range(d + 1)}
    index = {dl: {e: i for i, e in enumerate(mons[dl])} for dl in mons}
    box = {e: B.box_of(_Q(bnd[e][0]), _Q(bnd[e][1]), mb) for e in edges}
    # ---- the triple types
    types = []
    for tr in m.triples:
        a, b, c = tr
        info = m.tinfo[tr]
        ed = [(tr[i], tr[j]) for i, j in PAIRS]
        MT = 1
        for (pa, pb), third in zip(ed, (c, b, a)):
            if third == last[(pa, pb)]:
                MT *= n[third] - (third == pa) - (third == pb)
        # the box coordinate of the solution in the coordinate of the dyadic box: X = al * x + be
        aff = []
        for e in ed:
            lo, hi = bnd[e]
            rho, cc = box[e]
            aff.append((float(Fr(2 * rho, 1 << mb) / (hi - lo)), float((Fr(2 * cc, 1 << mb) - lo - hi) / (hi - lo))))
        ch = [_cheb_affine(d, al, be) for al, be in aff]                                  # [var][j] -> coefficients in x
        weights = []
        for bl in info["blocks"]:
            kind, dl = bl["kind"], bl["deg"]
            if kind == "one":
                gens, kap, deg, names = [], 1.0, 0, []
            elif kind[:2] in ("lo", "hi") and kind[2:].isdigit():
                var = int(kind[2:])
                lo, hi = bnd[ed[var]]
                I = ival(lo, hi)
                if kind[:2] == "lo":
                    gens, kap = [K.loGen(I, *VARS[var])], float(Fr(2) / ((hi - lo) * I.ld))
                else:
                    gens, kap = [K.hiGen(I, *VARS[var])], float(Fr(2) / ((hi - lo) * I.hd))
                deg, names = 1, [kind]
            elif kind == "det":
                gens, kap, deg, names = [K.detGen], 1.0 / bl["scale"], 3, ["det"]
            else:
                raise ValueError("a weight of the solution has no generator in the normal form: " + kind)
            assert dl == (D - deg) // 2
            E = bl["E"]
            nm = len(mons[dl])
            S = np.zeros((len(E), nm))                                                    # basis of the solution in the monomials
            for row, (e0, e1, e2) in enumerate(E):
                for i0, c0 in enumerate(ch[0][e0]):
                    for i1, c1 in enumerate(ch[1][e1]):
                        for i2, c2 in enumerate(ch[2][e2]):
                            v = c0 * c1 * c2
                            if v != 0.0:
                                S[row, index[dl][(i0, i1, i2)]] += v
            Uf = upper_tri(np.sqrt(kap) * (S.T @ psd_factor(mats[bl["name"]])))
            s = scale_of(float(np.max(np.abs(Uf))) if Uf.size else 0.0, bits, (Kb - mb * deg) // 2)
            cols = [[to_int(Uf[j, i], s) for j in range(i + 1)] for i in range(nm)]
            weights.append(dict(kind=kind, gens=gens, deg=deg, delta=dl, s=s, cols=cols))
        assert [w["kind"] for w in weights] == ["one", "lo0", "hi0", "lo1", "hi1", "lo2", "hi2", "det"], \
            "the weights are not the eight standard weights (N11.Circ.stdW)"
        # degree 6: the deltas 3, 2, ..., 2, 1 of `N11.Circ.stdW`; degree 8 (thirteen points, `N13/enum`): 4, 3, ..., 3, 2
        assert [w["delta"] for w in weights] == [(D - g) // 2 for g in (0, 1, 1, 1, 1, 1, 1, 3)]
        types.append(dict(type=tr, triples=m.counts[tr], MT=MT, weights=weights))
    form = dict(name=cfg.get("name"), n=n, C=C, q=q, D=D, d=d, m=mb, bits=bits, root_bits=root_bits, k1=k1, k2=k2, slots=slots,
                sF=sF, sP=sP, A0=A0, K=Kb, Y=Y, Kpoly=Kpoly, shares=shares, last=last, box=box, bounds=bnd, pen=pen,
                types=types, eps=Fr(eps, 1 << sP), convert_s=round(time.time() - t0, 2))
    return form


def _Q(x):
    """A fraction as an object with the attributes `p`, `q` (for `certgen.s3n9_box.box_of`)."""
    class Z:
        p, q = x.numerator, x.denominator
    return Z


def _cheb_affine(n, al, be):
    """`T_0, ..., T_n` of `al * x + be` as coefficient arrays in `x` (floats)."""
    from numpy.polynomial import polynomial as Pl
    lin = np.array([be, al])
    T = [np.array([1.0]), lin]
    for j in range(2, n + 1):
        T.append(Pl.polysub(2 * Pl.polymul(lin, T[j - 1]), T[j - 2]))
    return T[:n + 1]


# ----- the objects of the checker ----------------------------------------------------------------------------

def build(form, spread="mul", target=None, log=None, group=24):
    """The parameters, the certificate, the triple types with their constants and Chebyshev numbers (computed with
    the reference of the checker), the witnesses of the sign conditions, and the bound."""
    t0 = time.time()
    D, d, mb, q, C = form["D"], form["d"], form["m"], form["q"], form["C"]
    Q = C
    k1, k2, slots = form["k1"], form["k2"], form["slots"]
    rb, w0, sP = form["root_bits"], form["bits"], form["sP"]
    n = form["n"]
    Br = 1 << (rb - 1)
    roots, graw = [], []
    for a in range(C):
        byk, gk = [], []
        for k in range(d + 1):
            Ym = form["Y"][a, k]
            N = q * (d - k + 1)
            ncol = len(Ym[0]) if Ym and Ym[0] else 0
            byk.append([L.pack_digits([Ym[row][r] for row in range(N)], rb, Br) for r in range(ncol)])
            gk.append([[sum(Ym[p1][r] * Ym[p2][r] for r in range(ncol)) for p2 in range(N)] for p1 in range(N)])
        roots.append(byk); graw.append(gk)
    rmax = max(len(cols) for byk in roots for cols in byk)
    wG = 2 * rb - 2 + rmax.bit_length() + 1               # `gramOk` asks for r * 2^(2 rb - 2) < 2^(wG - 1)
    assert max(abs(x).bit_length() for gk in graw for Gm in gk for row in Gm for x in row) < wG
    grams = [[L.pack_digits([Gm[p1][p2] for p2 in range(len(Gm)) for p1 in range(len(Gm))], wG, 1 << (wG - 1)) for Gm in gk]
             for gk in graw]
    grams.append([])                                      # the class Q has no rooted block
    coefs = [x for l in form["Kpoly"].values() for x in l] + [x for l in form["shares"].values() for x in l]
    wP = max(abs(x).bit_length() for x in coefs) + 1
    aP, aF = form["A0"] - sP, form["A0"] - 2 * form["sF"]
    mons = {dl: B.monomials(dl, k1, k2) for dl in range(d + 1)}
    slot = lambda e: e[0] + k1 * e[1] + k2 * e[2]
    pk = lambda l: L.pack_digits(list(l) + [0] * (D + 1 - len(l)), wP, 1 << (wP - 1))
    order = L.cheb_order(D)
    # ---- tables in rows: the pair (a, b) is the entry b of the row a, the share of (a, b) for c the entry c of [a][b]
    Z = K.Box(0, 0, 0)
    boxR = [[Z] * q for _ in range(q)]
    HR = [[0] * q for _ in range(q)]
    lastR = [[0] * q for _ in range(q)]
    pR = [[[0] * q for _ in range(q)] for _ in range(q)]
    ivR = [[K.Ival(0, 0, 0, 0, 0, 0)] * q for _ in range(q)]
    mults = lambda a, b: [max(max(n[x] - (x == a), 0) - (x == b), 0) for x in range(q)]
    for a in range(q):
        for b in range(a, q):
            lastR[a][b] = max((x for x, mu in enumerate(mults(a, b)) if mu > 0), default=0)
    for (a, b), (rho, cc) in form["box"].items():
        boxR[a][b] = K.Box(rho, max(cc, 0), max(-cc, 0))
        HR[a][b] = pk(form["Kpoly"][(a, b)])
        assert lastR[a][b] == form["last"][(a, b)]
        lo, hi = form["bounds"][(a, b)]
        ivR[a][b] = ival(lo, hi)
    for (a, b, c), l in form["shares"].items():
        assert c < lastR[a][b]
        pR[a][b][c] = pk(l)
    cert = R2.certOfRows(n, boxR, HR, pR, grams, lastR)
    dom = R2.domOfRows(ivR)
    # ---- the triple types
    protos = []
    for t in form["types"]:
        weights = []
        for w in t["weights"]:
            cd, off = 0, 0
            for col in w["cols"]:
                cd |= L.pack_digits(col, w0, 1 << (w0 - 1)) << off
                off += w0 * len(col)
            mul = t["MT"] << (form["K"] - mb * w["deg"] - 2 * w["s"])
            weights.append((w["gens"], w["delta"], len(w["cols"]), cd, mul))
        protos.append(dict(type=t["type"], weights=weights, MT=t["MT"], triples=t["triples"]))
    P = K.Params(W=0, k1=k1, k2=k2, slots=slots, D=D, d=d, m=mb, q=q, rb=rb, wG=wG, wP=wP, w0=w0, wN=1, aP=aP, aF=aF)
    Bn = {dl: (1 << (w0 - 1)) * ((1 << (w0 * len(mons[dl]))) - 1) // K.mask(w0) for dl in mons}

    def ty_of(pr, plans, c2=0, Np=0, Nn=0):
        ws = []
        for gens, dl, r, cd, mul in pr["weights"]:
            col = (lambda i, dl=dl, cd=cd: L._spread(plans.get(dl, ("dot", None)), P.W, w0, [slot(e) for e in mons[dl]],
                                                     L.col_at(w0, Bn[dl], cd, i)))
            ws.append(K.Weight(gens, dl, r, col, mul))
        a, b, c = pr["type"]
        return K.TyX(a, b, c, ws, max(c2, 0), max(-c2, 0), Np, Nn)

    # the slot width for the computation of the residuals: the bound of the checker without constants and Chebyshev
    # numbers, with room for them
    b0 = 0
    for pr in protos:
        T = R2.tyOf2(Q, cert, ty_of(pr, {}))
        b0 = max(b0, R2.bound2(P, T, 0, 0))
    P.W = b0.bit_length() + 24
    M = P.W * slots
    half = sum(1 << (P.W * s + P.W - 1) for s in range(slots))
    for pr in protos:
        T = R2.tyOf2(Q, cert, ty_of(pr, {}))
        res = int((R2.residual2(P, T) + half) % (1 << M))
        Rint = {}
        for e in B.monomials(D, k1, k2):
            v = ((res >> (P.W * slot(e))) & K.mask(P.W)) - (1 << (P.W - 1))
            if v:
                Rint[e] = v
        used = {slot(e) for e in Rint}
        assert all(((res >> (P.W * s)) & K.mask(P.W)) == (1 << (P.W - 1)) for s in range(slots) if s not in used), \
            "the residual has a coefficient outside the monomials of degree at most D"
        N = B.cheb_int(Rint, D)
        slack = N.get((0, 0, 0), 0) - sum(abs(v) for kk, v in N.items() if kk != (0, 0, 0))
        c2 = slack >> D
        N[(0, 0, 0)] = N.get((0, 0, 0), 0) - (c2 << D)
        pr.update(c2=c2, N=N, Rint=Rint, l1=sum(abs(v) for v in N.values()))
    wN = max(max((abs(v).bit_length() for pr in protos for v in pr["N"].values()), default=1), 1)
    P.wN = wN
    for pr in protos:
        pr["Np"] = L.pack_digits([max(pr["N"].get(kk, 0), 0) for kk in order], wN)
        pr["Nn"] = L.pack_digits([max(-pr["N"].get(kk, 0), 0) for kk in order], wN)
    # the final slot width
    bmax = 0
    for pr in protos:
        T = R2.tyOf2(Q, cert, ty_of(pr, {}, pr["c2"], pr["Np"], pr["Nn"]))
        bmax = max(bmax, R2.bound2(P, T, K.chebSum(P, T.Np), K.chebSum(P, T.Nn)))
    P.W = bmax.bit_length() + 1
    P.W += (-P.W) % 32
    plans = {}
    for dl in mons:
        sl = [slot(e) for e in mons[dl]]
        mp = L.mul_plan(P.W, w0, sl) if spread == "mul" else None
        if mp is not None:
            plans[dl] = ("mul", mp)
        elif spread in ("mul", "pdep"):
            plans[dl] = ("pdep", L.pdep_plan(P.W, w0, sl))
        else:
            plans[dl] = ("dot", None)
    xs = [ty_of(pr, plans, pr["c2"], pr["Np"], pr["Nn"]) for pr in protos]
    tys = [R2.tyOf2(Q, cert, X) for X in xs]
    Mc = lcm(*[K.tmult(cert, X) for X in xs])
    bound = R2.boundValue2(P, cert, xs, sP, Mc)
    # the tables of the constants of the triple types (for the sorted triple)
    cPt = [[[0] * q for _ in range(q)] for _ in range(q)]
    cNt = [[[0] * q for _ in range(q)] for _ in range(q)]
    for X in xs:
        cPt[X.a][X.b][X.c], cNt[X.a][X.b][X.c] = X.c2p, X.c2n
    # the groups of triple types: one theorem for each
    groups = [list(range(i, min(i + group, len(xs)))) for i in range(0, len(xs), group)]
    # ---- the sign conditions
    signs = [[R2.NOSIGN] * q for _ in range(q)]
    pieces = 0
    for (a, b) in form["box"]:
        lo, hi = form["bounds"][(a, b)]
        if "signPoly" in form:
            from dataclasses import replace
            v = form["signPoly"][a,b]
            S = make_sign(replace(P,D=len(v)-1), sP, v, None, lo, hi, depth=form["signDepth"])
        else:
            S = make_sign(P, sP, form["Kpoly"][(a, b)], form["pen"][(a, b)], lo, hi)
        signs[a][b] = S
        pieces += len(S.cuts)
    return dict(P=P, tys=tys, xs=xs, cert=cert, dom=dom, protos=protos, roots=roots, grams=grams, plans=plans, mons=mons, Bn=Bn,
                tables=dict(n=n, box=boxR, H=HR, p=pR, last=lastR, iv=ivR, cP=cPt, cN=cNt), signs=signs, sP=sP, M=Mc,
                bound=bound, name=form["name"], bound_bits=bmax.bit_length(), sign_pieces=pieces, groups=groups,
                build_s=round(time.time() - t0, 2), spread=spread, Q=Q, pens_zero=R2.pensZeroR(signs))


def make_sign(P, sP, hK, pen, lo, hi, depth=40):
    """The witness of the sign condition `K + pen <= (2 - 2 t)^(-1/2)` on `[lo, hi]` (`R2.Sign2`). The cut points
    are `1 - lam / 2^depth`; a piece is accepted by the test of the Coulomb potential or by the test `K + pen <= 0`,
    and it is halved otherwise."""
    if pen is None:
        sc, pd = 1, [0, 0, 0]
    else:
        c, tau = pen
        co = [c * tau * tau, -2 * c * tau, c] if tau is not None else [c, 0 * c, 0 * c]      # `tau = None`: the constant `c`
        sc = lcm(*[(x * (1 << sP)).denominator for x in co])
        pd = [int(x * (1 << sP) * sc) for x in co]
    hf = [sc * h + (pd[j] if j < 3 else 0) for j, h in enumerate(hK)]
    Wu = max(abs(x).bit_length() for x in hf) + 2
    Hp = L.pack_digits(hf, Wu, 1 << (Wu - 1))
    Dn = (1 << sP) * sc
    s = depth
    E = 1 << s
    lam0 = -((-(E * (1 - lo)).numerator) // (E * (1 - lo)).denominator)                 # ceil
    y = E * (1 - hi)
    lamE = -((-y.numerator) // y.denominator) - 1                                         # the largest integer below y
    assert 0 <= lamE < lam0
    VBIG = max(512, 96 + 2 * max(Wu, Dn.bit_length()) + (2 * P.D + 1) * (s + 4))
    pp = U.Params(D=P.D // 2, W=Wu, aH=Wu, V=VBIG, s=s)

    def kind(lk, lk1):
        Bp, Bn = U.bern(pp, VBIG, Hp, Dn, lk, lk1)
        if U.ge_test(VBIG, 4 * pp.D + 4, Bp, Bn):
            return 0
        Sp, Sn = U.horner(pp, VBIG, Hp, lk, lk1)
        if U.ge_test(VBIG, 2 * pp.D + 2, Sn, Sp):
            return 1
        return None

    cuts, stack = [], [(lam0, lamE)]
    while stack:
        lk, lk1 = stack.pop()
        kd = kind(lk, lk1)
        if kd is not None:
            cuts.append(2 * lk1 + kd)
            continue
        if lk - lk1 < 2:
            raise ValueError(f"no sign certificate near t = {float(1 - Fr(lk, E)):.12f}")
        mid = (lk + lk1) // 2
        stack.append((mid, lk1))
        stack.append((lk, mid))
    V = 2
    prev = lam0
    for c in cuts:
        lam = c // 2
        B1p, B1n = U.bern(pp, 0, Hp, Dn, prev, lam) if c % 2 == 0 else U.horner(pp, 0, Hp, prev, lam)
        V = max(V, max(B1p, B1n).bit_length() + 2)
        prev = lam
    assert V < VBIG
    pp = U.Params(D=P.D // 2, W=Wu, aH=Wu, V=V, s=s)
    pe = R2.Pen(max(pd[0], 0), max(-pd[0], 0), max(pd[1], 0), max(-pd[1], 0), max(pd[2], 0), max(-pd[2], 0))
    return R2.Sign2(pp, Hp, sc, pe, lam0, cuts)


def selfcheck(d, target=None, log=None):
    """The reference accepts everything: the Gram matrices, every triple type, the tables, the domain, the sign
    conditions and, with a target `(tp, tq)`, the bound."""
    P, C, xs, Q = d["P"], d["cert"], d["xs"], d["Q"]
    assert R2.gramsOk(P, C, d["roots"], Q), "the reference rejects a Gram matrix"
    assert R2.tablesOk(P, C, xs), "the tables are not accepted"
    for g in d["groups"]:
        assert R2.tysOk(P, Q, C, [xs[i] for i in g]), ("the reference rejects a type of the group", g)
    # the weights of every triple type are those that `N11.Circ.stdW` builds from the domain
    slot = lambda e: e[0] + P.k1 * e[1] + P.k2 * e[2]
    sp = {dl: (lambda x, dl=dl: L._spread(d["plans"][dl], P.W, P.w0, [slot(e) for e in d["mons"][dl]], x)) for dl in (1, 2, 3)}
    r3, r2, r1 = (len(d["mons"][dl]) for dl in (3, 2, 1))
    for X, pr in zip(xs, d["protos"]):
        Ws = R2.stdW(d["dom"], P.w0, sp[3], sp[2], sp[1], d["Bn"][3], d["Bn"][2], d["Bn"][1], r3, r2, r1, X.a, X.b, X.c,
                     [w[3] for w in pr["weights"]], [w[4] for w in pr["weights"]])
        assert len(Ws) == len(X.weights)
        for w1, w2 in zip(Ws, X.weights):
            assert (w1.gens, w1.delta, w1.r, w1.mul) == (w2.gens, w2.delta, w2.r, w2.mul), "a weight is not a standard weight"
            assert all(w1.col(i) == w2.col(i) for i in (0, w1.r - 1)), "a column is not that of the standard weight"
    assert K.domOk(P, C, d["dom"], xs), "the check of the domain fails"
    assert R2.signsOk2(P, C, d["dom"], d["sP"], lambda a, b: R2.signOfRows(d["signs"], a, b)), "a sign condition fails"
    if target is not None:
        T = d["tables"]
        cP = lambda a, b, c: R2.constOfRows(T["cP"], a, b, c)
        cN = lambda a, b, c: R2.constOfRows(T["cN"], a, b, c)
        assert R2.boundOk3(P, C, xs, cP, cN, d["sP"], d["M"], *target), "the bound does not exceed the target"
        assert R2.boundOk2(P, C, xs, d["sP"], d["M"], *target), "the two checks of the bound differ"


def load(cfg_path, sol_path):
    import tbx
    cfg = json.load(open(cfg_path))
    m = tbx.ModelX(cfg)
    z = np.load(sol_path)
    return cfg, m, z["vfree"], z["vpsd"]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("config"); ap.add_argument("solution")
    ap.add_argument("--target", default=None, help="P/Q: the bound has to exceed it")
    ap.add_argument("--bits", type=int, default=40)
    ap.add_argument("--root-bits", type=int, default=46)
    ap.add_argument("--share-bits", type=int, default=44)
    ap.add_argument("--box-bits", type=int, default=8)
    ap.add_argument("--eps-bits", type=int, default=30)
    ap.add_argument("--pen-c", default=None)
    ap.add_argument("--tau-bits", type=int, default=24)
    ap.add_argument("--root-drop", type=float, default=1e-18)
    ap.add_argument("--reference", type=float, default=40.596450508190605)
    ap.add_argument("--no-check", action="store_true")
    a = ap.parse_args()
    log = lambda *x: print(*x, file=sys.stderr, flush=True)
    t0 = time.time()
    cfg, m, vfree, vpsd = load(a.config, a.solution)
    t1 = time.time()
    form = convert(cfg, m, vfree, vpsd, a.bits, a.root_bits, a.share_bits, a.box_bits, a.eps_bits, a.pen_c, a.tau_bits, log,
                   a.root_drop)
    t2 = time.time()
    d = build(form, log=log)
    t3 = time.time()
    tgt = None
    if a.target:
        f = Fr(a.target)
        tgt = (f.numerator, f.denominator)
    if not a.no_check:
        selfcheck(d, tgt, log)
    t4 = time.time()
    P = d["P"]
    fl = lambda x: float(x)
    rec = dict(kind="n11-normal-form", name=form["name"], class_sizes=form["n"][:-1], D=form["D"], triple_types=len(d["protos"]),
               bound=fl(d["bound"]), bound_minus_reference=fl(d["bound"] - Fr(a.reference)),
               float_bound=float(m.bound(vfree, vpsd)), float_bound_minus_reference=float(m.bound(vfree, vpsd)) - a.reference,
               loss=float(m.bound(vfree, vpsd)) - fl(d["bound"]), eps=fl(form["eps"]), pairs_eps=fl(form["eps"]) * 55,
               residual_l1_sum=fl(sum(Fr(pr["l1"] * pr["triples"], pr["MT"] << (form["K"] + form["D"])) for pr in d["protos"])),
               W=P.W, slots=P.slots, k1=P.k1, k2=P.k2, m=P.m, q=P.q, rb=P.rb, wG=P.wG, wP=P.wP, w0=P.w0, wN=P.wN, aP=P.aP, aF=P.aF,
               sF=form["sF"], sP=form["sP"], K=form["K"], bound_bits=d["bound_bits"], sign_pieces=d["sign_pieces"],
               columns=sum(len(w["cols"]) for t in form["types"] for w in t["weights"]),
               root_columns=sum(len(c) for byk in d["roots"] for c in byk),
               placement={str(dl): kind for dl, (kind, _) in d["plans"].items()},
               seconds=dict(model=round(t1 - t0, 2), convert=round(t2 - t1, 2), build=round(t3 - t2, 2), reference=round(t4 - t3, 2)),
               checked=not a.no_check, target=a.target)
    print(json.dumps(rec, indent=1))
