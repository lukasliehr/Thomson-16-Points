"""T8, typed certificates: the leaves for the checker `CAP/Wsos/Kernel.lean`.

    python -m certgen.s3n9_leaves CERT.json OUT_DIR NAME [--bits 32] [--root-bits 44] [--box-bits 8] [--spread pdep|dot]

The program converts a typed certificate of the source into the normal form in the coordinates of
the box (`certgen/s3n9_box.py`, exact), writes the data of the checker, runs the reference of the
checker (`certgen/wsos.py`) on every triple type and compares the packed residual with the exact
polynomial, and writes two Lean modules:

* `<NAME>C`: the parameters, the factors of the rooted blocks with their Gram matrices and the
  theorems `CAP.Wsos.gramOk ... = true`, the functions that place the entries of a column at the
  slots of the monomials (these functions are not trusted: the checker masks their values), the
  data of the certificate that belong to classes, pairs and shares (`cert : CAP.Wsos.Cert`), the
  domain as the source declares it (`dom : CAP.Wsos.Dom`: the intervals of the pair types and the
  further inequalities of the triple types), and the witnesses of the sign conditions with the theorem
  `CAP.Wsos.signsOk params cert dom sP sign = true`;
* `<NAME>`: for every triple type its own data `x : CAP.Wsos.TyX` and the theorem
  `CAP.Wsos.checkTy params (CAP.Wsos.tyOf cert x) = true`, closed by the kernel. The record that the
  checker reads is a function of the certificate and of `x` (`CAP/Wsos/Cert.lean`; reference:
  `tyOf` in `certgen/wsos.py`), so all triple types use the same pair polynomials, shares and rooted
  blocks. At its end the list `xs` of the triple types and the theorems `CAP.Wsos.domOk ... = true`
  (the domain of the checker contains the domain of the source) and `CAP.Wsos.boundOk ... = true` (the
  bound exceeds 35/2).

The generators of the weights are written in the forms of `CAP.Wsos.domGens`: the end points of an
interval, the Gram determinant, and the six inequalities of Cauchy and Schwarz are fixed data; every
other inequality of the source becomes an entry of `dom.cuts` and thus a hypothesis of the theorem. A
sign condition `H <= 1 / (2 - 2 t)` on the interval `[lo, hi]` of a pair type becomes an instance of E3
(`certgen/unipos_poly.py`) for `den^n (2^sP - (2 - 2 y / den) Hs(y / den))` on `[lo den, hi den]`.

With `--claims FILE` the program reads the claims of the source that the certificate serves (a list of
objects with `name`, `sizes` and the intervals `K` of the pair types), finds the witnesses of the
conditions (D1) and (D2) of the source (`make_claim`), and writes for every claim the object
`claim<k> : CAP.Wsos.Claim` and the theorem `CAP.Wsos.claimOk params cert dom claim<k> = true` into the
second module.

`statement` writes the statement module of a list of certificates: the theorems of soundness of
`CAP/Wsos` applied to the theorems of the leaves, the hypotheses `CAP.Wsos.CertHolds` of the theorem
of the schema S3, the sign conditions, the theorem of every certificate (`energy`, an instance of
`CAP.Wsos.energy_gt_fin`): the energy exceeds 35/2 on the domain of the source, and for every claim the
theorem `energy_claim<k>`: the energy exceeds 35/2 for every configuration of the claim.

Columns. The factor of a weight is upper triangular in the order of the slots of the monomials;
column `i` has `i + 1` entries of `bits` bits with the bias `2^(bits - 1)`, and the columns of a
weight are stored one after the other in one number. The entries are placed at their slots either
by two multiplications and two masks (`mul_plan`, used when its test of the layout succeeds) or by
steps that move a part of the entries (`pdep_plan`).
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import gcd, lcm

from . import emit_lean as E
from . import s3n9_box as B
from . import unipos_poly as U
from . import wsos as K


def pdep_plan(W, w0, slots):
    """The steps `(mask, shift)` that move digit `j` of width `w0` from the bit `w0 * j` to the bit
    `W * slots[j]`; `slots` increases."""
    g = gcd(W, w0)
    disp = [(W * s - w0 * j) // g for j, s in enumerate(slots)]
    assert all(x >= 0 for x in disp) and all(a <= b for a, b in zip(disp, disp[1:]))
    steps = []
    for b in range(max(disp).bit_length() - 1, -1, -1):
        mv = 0
        for j, dj in enumerate(disp):
            if (dj >> b) & 1:
                mv |= K.mask(w0) << (w0 * j + g * ((dj >> (b + 1)) << (b + 1)))
        steps.append((mv, g << b))
    return steps


def mul_plan(W, w0, slots):
    """`(K1, mask1, K2, mask2)` with `((x * K1 & mask1) * K2) & mask2` = the number with digit `j` of
    `x` at the bit `W * slots[j]`, for every `x` with digits of width `w0`; `None` if the test of
    the layout fails. A run is a maximal sequence of consecutive slots. The first product moves
    every run to its first slot (the entries of a run keep the distance `w0`); the second product
    moves entry `a` of every run by `a * (W - w0)`. Both products also produce copies at other
    places; the test shows that these copies, with their carries, do not meet the places that the
    masks keep."""
    n = len(slots)
    runs, j = [], 0
    while j < n:
        l = 1
        while j + l < n and slots[j + l] == slots[j] + l:
            l += 1
        runs.append((j, slots[j], l))
        j += l

    def safe(wanted, garbage):
        """No copy, with the carries of the sum of all copies, reaches a place that the mask keeps. The copies
        are grouped into zones: a zone `[lo, hi)` contains fields whose sum is below `2^(hi - lo)`."""
        if any(g < 0 for g in garbage) or len(set(wanted)) != len(wanted):
            return False
        zones = []                                      # [lo, largest possible sum of the fields of the zone]
        for g in sorted(garbage):
            if zones and g <= zones[-1][0] + zones[-1][1].bit_length():
                zones[-1][1] += K.mask(w0) << (g - zones[-1][0])
            else:
                zones.append([g, K.mask(w0)])
        ext = [(lo, lo + mx.bit_length()) for lo, mx in zones]
        k = 0
        for wpos in sorted(wanted):
            while k < len(ext) and ext[k][1] <= wpos:
                k += 1
            if k < len(ext) and ext[k][0] < wpos + w0:
                return False
        return True

    K1 = sum(1 << (W * tau - w0 * j0) for j0, tau, l in runs)
    wanted = [W * tau + w0 * a for j0, tau, l in runs for a in range(l)]
    garbage = [W * taup + w0 * (j0 + a - j0p) for j0p, taup, lp in runs for j0, tau, l in runs if j0 != j0p for a in range(l)]
    if not safe(wanted, garbage):
        return None
    mask1 = sum(K.mask(w0) << x for x in wanted)
    L = max(l for _, _, l in runs)
    K2 = sum(1 << (a * (W - w0)) for a in range(L))
    wanted2 = [W * (tau + a) for j0, tau, l in runs for a in range(l)]
    garbage2 = [W * tau + w0 * a + ap * (W - w0) for j0, tau, l in runs for a in range(l) for ap in range(L) if ap != a]
    if not safe(wanted2, garbage2):
        return None
    mask2 = sum(K.mask(w0) << x for x in wanted2)
    return K1, mask1, K2, mask2


def stage(mv, sh, x):
    t = x & mv
    return (x - t) + (t << sh)


def col_at(w0, Bn, cd, i):
    """Reference of `CAP.Wsos.colAt`: column `i` out of `cd`, followed by entries equal to the bias."""
    wi = w0 * (i + 1)
    c = (cd >> (w0 * ((i * (i + 1)) // 2))) & K.mask(wi)
    return c + (Bn - (Bn & K.mask(wi)))


def spread_dot(W, w0, slots, x):
    """Reference of `CAP.Wsos.spreadDot`: digit `j` of `x` to the slot `slots[j]`."""
    out = 0
    for s in slots:
        out += (x & K.mask(w0)) << (W * s)
        x >>= w0
    return out


def pack_digits(vals, w, bias=0):
    x = 0
    for i, v in enumerate(vals):
        assert 0 <= v + bias < (1 << w), (v, w)
        x |= (v + bias) << (w * i)
    return x


def cheb_order(D):
    return [(k1, k2, k3) for k3 in range(D + 1) for k2 in range(D + 1 - k3) for k1 in range(D + 1 - k2 - k3)]


def gen_poly(g):
    """The polynomial of a generator: {exponent: coefficient}, without zeros."""
    out = {}
    for tm in g.terms:
        e = (tm.e1, tm.e2, tm.e3)
        out[e] = out.get(e, 0) + tm.cp - tm.cn
    return {e: v for e, v in out.items() if v != 0}


def gen_of(ip):
    """The generator with the terms of an integer polynomial, in the order of the exponents."""
    return K.Gen(max(sum(e) for e in ip), [K.Term(max(v, 0), max(-v, 0), *e) for e, v in sorted(ip.items())])


CAUCHY = (K.csGenU, K.csGenV, K.csGenT, K.csGenUm, K.csGenVm, K.csGenTm)
VARS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def make_sign(P, sP, H, lo, hi):
    """The witness of the sign condition of a pair type (`CAP.Wsos.Sign`): an instance of E3 for the polynomial
    `den^n (2^sP - (2 - 2 y / den) Hs(y / den))`, `n = D + 1`, on `[lo den, hi den]`, where `Hs` has the signed digits
    of `H` and `den` is the common denominator of `lo` and `hi`."""
    n = P.D + 1
    h = [K.hDig(P, H, j) - (1 << (P.wP - 1)) for j in range(P.D + 1)] + [0]
    den = lcm(lo.denominator, hi.denominator)
    Q = [(den ** n << sP) - 2 * den ** n * h[0]] + [-2 * den ** (n - j) * (h[j] - h[j - 1]) for j in range(1, n + 1)]
    Pm, Pp, c0, cuts = U.make(Q, lo * den, hi * den, False)
    return K.Sign(Pm, Pp, c0, cuts, den)


def build(form, spread="mul"):
    """The parameters and, for every triple type, the object of the reference and what the emitter needs."""
    D, m = form["D"], form["m"]
    d = D // 2
    k1, k2, slots = form["k1"], form["k2"], form["slots"]
    rb, w0 = form["root_bits"], form["bits"]
    q = len(form["n"])
    Br = 1 << (rb - 1)
    roots, graw = [], []
    for a in range(q):
        byk, gk = [], []
        for k in range(d + 1):
            Ym = form["Y"][a, k]
            N = q * (d - k + 1)
            ncol = len(Ym[0]) if Ym and Ym[0] else 0
            byk.append([pack_digits([Ym[row][r] for row in range(N)], rb, Br) for r in range(ncol)])
            gk.append([[sum(Ym[p1][r] * Ym[p2][r] for r in range(ncol)) for p2 in range(N)] for p1 in range(N)])
        roots.append(byk); graw.append(gk)
    rmax = max(len(cols) for byk in roots for cols in byk)
    wG = 2 * rb - 2 + rmax.bit_length() + 1               # `gramOk` asks for r * 2^(2 rb - 2) < 2^(wG - 1)
    assert max(abs(x).bit_length() for gk in graw for Gm in gk for row in Gm for x in row) < wG
    grams = [[pack_digits([Gm[p1][p2] for p2 in range(len(Gm)) for p1 in range(len(Gm))], wG, 1 << (wG - 1)) for Gm in gk]
             for gk in graw]
    coefs = [x for t in form["types"] for s in t["shares"] for x in
             (s["coef"] if s["kind"] == "given" else s["H"] + [y for _, _, l in s["others"] for y in l])]
    wP = max(abs(x).bit_length() for x in coefs) + 1
    wN = max(abs(v).bit_length() for t in form["types"] for v in t["cheb"].values())
    aP, aF = form["A0"] - form["sP"], form["A0"] - 2 * form["sF"]
    mons = {dl: B.monomials(dl, k1, k2) for dl in range(d + 1)}
    slot = lambda e: e[0] + k1 * e[1] + k2 * e[2]
    pk = lambda l: pack_digits(l + [0] * (D + 1 - len(l)), wP, 1 << (wP - 1))
    order = cheb_order(D)
    # the tables of the certificate: pairs at the index a * q + b, shares at (a * q + b) * q + c
    n = form["n"]
    boxT, HT, lastT, pT = [K.Box(0, 0, 0)] * (q * q), [0] * (q * q), [0] * (q * q), [0] * (q ** 3)
    mults = lambda a, b: [max(max(n[x] - (x == a), 0) - (x == b), 0) for x in range(q)]
    for a in range(q):
        for b in range(a, q):
            lastT[a * q + b] = max((x for x, mu in enumerate(mults(a, b)) if mu > 0), default=0)
    for t in form["types"]:
        a, b, c = t["type"]
        for (pa, pb), (rho, cc) in zip(((a, b), (a, c), (b, c)), t["boxes"]):
            bx = K.Box(rho, max(cc, 0), max(-cc, 0))
            assert boxT[pa * q + pb] in (K.Box(0, 0, 0), bx), "two boxes for one pair type"
            boxT[pa * q + pb] = bx
        for s in t["shares"]:
            pa, pb = s["pair"]
            assert pa <= pb
            if s["kind"] == "given":
                assert s["third"] != lastT[pa * q + pb]
                pT[(pa * q + pb) * q + s["third"]] = pk(s["coef"])
            else:
                mu = mults(pa, pb)
                assert s["third"] == lastT[pa * q + pb] and s["mult"] == mu[s["third"]]
                assert all(mu[x] == mx for x, mx, _ in s["others"]) and \
                    {x for x, _, _ in s["others"]} == {x for x in range(s["third"]) if mu[x] > 0}
                HT[pa * q + pb] = pk(s["H"])
                for x, _, l in s["others"]:
                    pT[(pa * q + pb) * q + x] = pk(l)
    cert = K.certOfLists(q, n, boxT, HT, pT, grams, lastT)
    # the domain as the source declares it: the intervals of the pair types and the cuts of the triple types that
    # are not instances of the inequality of Cauchy and Schwarz
    ivT = [K.Ival(0, 0, 0, 0, 0, 0)] * (q * q)
    for (pa, pb), (lo, hi) in form["pair_bounds"].items():
        assert pa <= pb and lo <= hi
        ivT[pa * q + pb] = K.Ival(max(lo.numerator, 0), max(-lo.numerator, 0), lo.denominator,
                                  max(hi.numerator, 0), max(-hi.numerator, 0), hi.denominator)
    cutsT, families = [], {}
    for t in form["types"]:
        gs = []
        for fam, ip in t["cuts"]:
            auto = any(gen_poly(k) == ip for k in CAUCHY)
            families[(fam, "automatic" if auto else "hypothesis")] = families.get((fam, "automatic" if auto else "hypothesis"), 0) + 1
            if not auto and not K.genMem(gen_of(ip), gs):
                gs.append(gen_of(ip))
        if gs:
            cutsT.append(K.Cuts(*t["type"], gs))
    dom = K.domOfLists(q, ivT, cutsT)

    def canon(name, tr, ip):
        """The generator of a factor of a weight, in the form that `CAP.Wsos.domGens` contains."""
        if name == "det":
            g = K.detGen
        elif name[:2] in ("lo", "hi") and name[2:].isdigit():
            i = int(name[2:])
            pa, pb = ((tr[0], tr[1]), (tr[0], tr[2]), (tr[1], tr[2]))[i]
            g = (K.loGen if name[:2] == "lo" else K.hiGen)(ivT[pa * q + pb], *VARS[i])
        else:
            g = next((k for k in CAUCHY if gen_poly(k) == ip), None) or gen_of(ip)
        assert gen_poly(g) == ip, ("a generator of a weight is not the one of the domain", name, tr)
        return g

    protos = []
    for t in form["types"]:
        a, b, c = t["type"]
        weights = []
        for w in t["weights"]:
            names = [f for f in w["factors"] if f != "one"]
            assert len(names) == len(w["gens"])
            gens = [canon(f, t["type"], ip) for f, ip in zip(names, w["gens"])]
            cd, off = 0, 0
            for col in w["cols"]:
                cd |= pack_digits(col, w0, 1 << (w0 - 1)) << off
                off += w0 * len(col)
            mul = (t["MT"] * form["fd"]) << (form["K"] - m * w["deg"] - 2 * w["s"])
            weights.append((gens, w["delta"], len(w["cols"]), cd, mul))
        N = t["cheb"]
        Np = pack_digits([max(N.get(k, 0), 0) for k in order], wN)
        Nn = pack_digits([max(-N.get(k, 0), 0) for k in order], wN)
        protos.append(dict(type=t["type"], weights=weights, c2p=max(t["c2"], 0), c2n=max(-t["c2"], 0), Np=Np, Nn=Nn,
                           Rint=t["Rint"], c2=t["c2"]))
    # the slot width: from the bound of the checker, which does not depend on it
    P = K.Params(W=0, k1=k1, k2=k2, slots=slots, D=D, d=d, m=m, q=q, rb=rb, wG=wG, wP=wP, w0=w0, wN=wN, aP=aP, aF=aF)
    Bn = {dl: (1 << (w0 - 1)) * ((1 << (w0 * len(mons[dl]))) - 1) // K.mask(w0) for dl in mons}

    def ty_of(pr, plans):
        ws = []
        for gens, dl, r, cd, mul in pr["weights"]:
            col = (lambda i, dl=dl, cd=cd: _spread(plans.get(dl), P.W, w0, [slot(e) for e in mons[dl]], col_at(w0, Bn[dl], cd, i)))
            ws.append(K.Weight(gens, dl, r, col, mul))
        a, b, c = pr["type"]
        return K.TyX(a, b, c, ws, pr["c2p"], pr["c2n"], pr["Np"], pr["Nn"])

    bmax = 0
    for pr in protos:
        T = K.tyOf(cert, ty_of(pr, {}))
        bmax = max(bmax, K.bound(P, T, K.chebSum(P, T.Np), K.chebSum(P, T.Nn)))
    P.W = bmax.bit_length() + 1
    P.W += (-P.W) % 32
    plans = {}
    for dl in mons:
        sl = [slot(e) for e in mons[dl]]
        mp = mul_plan(P.W, w0, sl) if spread == "mul" else None
        if mp is not None:
            plans[dl] = ("mul", mp)
        elif spread in ("mul", "pdep"):
            plans[dl] = ("pdep", pdep_plan(P.W, w0, sl))
        else:
            plans[dl] = ("dot", None)
    xs = [ty_of(pr, plans) for pr in protos]
    tys = [K.tyOf(cert, X) for X in xs]
    # the witnesses of the sign conditions, and the common multiple of the multiplicities of the triple types
    signs = [K.Sign(U.Params(0, 0, 0, 0, 0, 0, 0), 0, 0, [], 0)] * (q * q)
    for (pa, pb), (lo, hi) in form["pair_bounds"].items():
        if K.pcnt(cert, pa, pb) > 0:
            signs[pa * q + pb] = make_sign(P, form["sP"], HT[pa * q + pb], lo, hi)
    M = lcm(*[K.tmult(cert, X) for X in xs])
    return dict(P=P, tys=tys, xs=xs, cert=cert, tables=dict(n=n, box=boxT, H=HT, p=pT, last=lastT, iv=ivT, cuts=cutsT),
                protos=protos, roots=roots, grams=grams, plans=plans, mons=mons, Bn=Bn, spread=spread,
                bound_bits=bmax.bit_length(), name=form["name"], dom=dom, signs=signs, sP=form["sP"], M=M,
                bound=Fr(int(form["bound"].p), int(form["bound"].q)), cut_families=families)


TARGET = (35, 2)            # the bound of every certificate exceeds 35/2
TSEP = Fr(1089, 2000)       # the separation bound of the source: every interval of a claim lies below it


def ival(lo, hi):
    """The interval `[lo, hi]` of two fractions as an object of the reference."""
    return K.Ival(max(lo.numerator, 0), max(-lo.numerator, 0), lo.denominator,
                  max(hi.numerator, 0), max(-hi.numerator, 0), hi.denominator)


def sqrt_frac(r, digits):
    """The square root of the fraction `r >= 0` if it is rational, otherwise a fraction within `10^-digits` of it."""
    from math import isqrt
    a, b = r.numerator, r.denominator
    if isqrt(a) ** 2 == a and isqrt(b) ** 2 == b:
        return Fr(isqrt(a), isqrt(b))
    return Fr(isqrt(a * b * 100 ** digits), b * 10 ** digits)


def make_claim(d, name, sizes, Kiv, T=TSEP):
    """A claim of the source as an object of the reference (`CAP.Wsos.Claim`), with the witnesses that the check
    `claimOk` needs. `Kiv` maps every pair type that occurs to its interval.

    (D1) For a pair type whose interval in the domain begins above the interval of the claim, the lower end has to
    be a cap bound: for a one-edge type `w` with the cap `c = -max K_w`, a point `p` of a class of `w` with the
    partner `p'`, and a point `y` whose class is not that of `p'`, `<p, y> >= -(a T) - sqrt(1 + a^2 - 2 a c)` for
    every `a >= 0`. The best `a` is `c - T sqrt((1 - c^2) / (1 - T^2))`, which gives the number `L(c)` of the
    source; the witness is this number if it is rational, otherwise a fraction near it.
    (D2) A cut `kap (the two inner products of the root) + B (the third) + G` needs a one-edge type of the root
    whose partner class is not among the two other classes, and `a >= 0` with
    `G / kap >= beta + 2 a T + (1 + a^2 - 2 a c) / (2 beta)`, `beta = B / kap`; the best `a` is
    `max(0, c - 2 beta T)`, a rational number."""
    P, C, dom = d["P"], d["cert"], d["dom"]
    q = P.q
    assert list(sizes) == list(d["tables"]["n"]), ("the class structure of the claim is not that of the certificate", name)
    occ = [(a, b) for a in range(q) for b in range(a, q) if K.pcnt(C, a, b) > 0]
    assert set(Kiv) == set(occ), ("the claim does not give the intervals of the pair types that occur", name)
    ivK = [K.Ival(0, 0, 0, 0, 0, 0)] * (q * q)
    for (a, b), (lo, hi) in Kiv.items():
        assert -1 <= lo <= hi <= T, ("an interval of the claim is not in [-1, T]", name, (a, b))
        ivK[a * q + b] = ival(lo, hi)
    tp, tq = T.numerator, T.denominator
    Cl = K.claimOfLists(q, ivK, [], [], tp, tq)
    edges = sorted(((-Kiv[w][1], w) for w in ((w1, w2) for w1 in range(q) for w2 in range(w1, q)) if K.oneEdge(q, C, *w)),
                   reverse=True)                                      # (cap, one-edge type), the largest cap first
    caps, ncap = [K.CapW(0, 0, 0, 0, 0)] * (q * q), 0
    for a, b in occ:
        J, Kc = dom.iv(a, b), ivK[a * q + b]
        if K.loLeLo(J, Kc):
            continue
        found = None
        for c, (w1, w2) in edges:
            for kind, (sd, ot) in ((1, (a, b)), (2, (b, a))):
                if found or not (K.inEdge(w1, w2, sd) and K.partnerOf(w1, w2, sd) != ot):
                    continue
                for digits in (6, 12, 24, 48):
                    lam = max(c - T * sqrt_frac((1 - c * c) / (1 - T * T), digits), Fr(0))
                    wit = K.CapW(kind, w1, w2, lam.numerator, lam.denominator)
                    if K.capLow(q, C, Cl, J, Kc, wit, a, b):
                        found = wit
                        break
        assert found, ("the lower end of an interval of the domain is neither that of the claim nor a cap bound", name, (a, b))
        caps[a * q + b] = found
        ncap += 1
    sups, ncut = [], 0
    for X in d["tables"]["cuts"]:
        for g in X.gens:
            ncut += 1
            if any(K.supOk(q, C, Cl, X.a, X.b, X.c, g, w) for w in sups):
                continue
            ip = gen_poly(g)
            G, cu, cv, ct = (ip.get(e, 0) for e in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)))
            found = None
            for r, (k1, k2, Bc) in enumerate(((cu, cv, ct), (cu, ct, cv), (cv, ct, cu))):
                if found or k1 != k2 or k1 <= 0 or Bc <= 0 or set(ip) - {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}:
                    continue
                for c, (w1, w2) in edges:
                    al = max(c - 2 * Fr(Bc, k1) * T, Fr(0))
                    wit = K.SupW(r, w1, w2, k1, Bc, max(G, 0), al.numerator, al.denominator)
                    if K.supOk(q, C, Cl, X.a, X.b, X.c, g, wit):
                        found = wit
                        break
            assert found, ("a cut of the domain is not a support polynomial of the claim", name, (X.a, X.b, X.c), ip)
            sups.append(found)
    Cl = K.claimOfLists(q, ivK, caps, sups, tp, tq)
    assert K.claimOk(P, C, dom, Cl), ("the reference rejects the claim", name)
    return dict(name=name, K=ivK, cap=caps, sup=sups, tp=tp, tq=tq, claim=Cl, cap_bounds=ncap, support_cuts=ncut)


def read_claims(path):
    """The claims of a certificate from a file: a list of objects with `name`, `sizes` and `K`, where `K` maps
    the pair type `"a,b"` to the two end points of its interval, written as fractions."""
    out = []
    for c in json.load(open(path)):
        Kiv = {tuple(int(x) for x in k.split(",")): (Fr(v[0]), Fr(v[1])) for k, v in c["K"].items()}
        out.append((c["name"], c["sizes"], Kiv))
    return out


def wholecheck(d):
    """The reference accepts the three checks on the certificate as a whole (`CAP/Wsos/CertKernel.lean`), and
    the bound that the checker forms is the bound of the normal form."""
    P, C, xs = d["P"], d["cert"], d["xs"]
    assert K.domOk(P, C, d["dom"], xs), "the check of the domain fails"
    assert K.signsOk(P, C, d["dom"], d["sP"], lambda a, b: K.signOf(P.q, d["signs"], a, b)), "a sign condition fails"
    assert K.boundValue(P, C, xs, d["sP"], d["M"]) == d["bound"], "the bound of the checker is not that of the normal form"
    assert K.boundOk(P, C, xs, d["sP"], d["M"], *TARGET), "the bound does not exceed the target"


def _spread(plan, W, w0, slots, x):
    kind, data = plan
    if kind == "mul":
        K1, m1, K2, m2 = data
        return (((x * K1) & m1) * K2) & m2
    if kind == "pdep":
        for mv, sh in data:
            x = stage(mv, sh, x)
        return x
    return spread_dot(W, w0, slots, x)


def selfcheck(d, log=None):
    """The reference of the checker accepts every type, and its packed residual is the exact polynomial."""
    P = d["P"]
    M = P.W * P.slots
    import random
    rnd = random.Random(1)
    for dl, mons in d["mons"].items():                    # the placement of the entries, on random and extreme columns
        sl = [e[0] + P.k1 * e[1] + P.k2 * e[2] for e in mons]
        for x in [0, (1 << (P.w0 * len(sl))) - 1] + [rnd.getrandbits(P.w0 * len(sl)) for _ in range(20)]:
            assert _spread(d["plans"][dl], P.W, P.w0, sl, x) == spread_dot(P.W, P.w0, sl, x), ("placement", dl)
    for a, byk in enumerate(d["roots"]):
        for k, cols in enumerate(byk):
            assert K.gramOk(P, P.d - k, cols, d["grams"][a][k]), ("the reference rejects a Gram matrix", a, k)
    assert K.certHoldsFlags(P, d["cert"], d["xs"]), "the decidable hypotheses of CertHolds fail"
    for T, pr in zip(d["tys"], d["protos"]):
        t0 = time.time()
        exact = sum(v << (P.W * (e[0] + P.k1 * e[1] + P.k2 * e[2])) for e, v in pr["Rint"].items()) - pr["c2"]
        got = K.residual(P, T)
        assert (got - exact) % (1 << M) == 0, ("the packed residual is not the exact polynomial", pr["type"])
        assert K.check_ty(P, T), ("the reference rejects the type", pr["type"])
        if log:
            log(f"  type {pr['type']}: reference accepts, {time.time() - t0:.1f} s")


# ----- Lean -------------------------------------------------------------------------------------

GEN = "python -m certgen.s3n9_leaves"


def hx(x):
    return f'hex% "{x:x}"' if x > 0xffff else str(x)


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def emit(d, out, name, claims=()):
    os.makedirs(out, exist_ok=True)
    P = d["P"]
    q = len(d["roots"])
    body = (f"noncomputable def params : CAP.Wsos.Params :=\n  ⟨{P.W}, {P.k1}, {P.k2}, {P.slots}, {P.D}, {P.d}, {P.m}, {P.q}, "
            f"{P.rb}, {P.wG}, {P.wP}, {P.w0}, {P.wN}, {P.aP}, {P.aF}⟩\n\n")
    for a, byk in enumerate(d["roots"]):
        for k, cols in enumerate(byk):
            body += (f"noncomputable def y{a}_{k} : List Nat := {lst(hx(c) for c in cols)}\n"
                     f"noncomputable def g{a}_{k} : Nat := {hx(d['grams'][a][k])}\n"
                     f"theorem gram{a}_{k} : CAP.Wsos.gramOk params {P.d - k} y{a}_{k} g{a}_{k} = true := by\n  decide +kernel\n")
        body += f"noncomputable def gram{a} : List Nat := {lst(f'g{a}_{k}' for k in range(len(byk)))}\n"
    body += "\n"
    slot = lambda e: e[0] + P.k1 * e[1] + P.k2 * e[2]
    for dl, mons in d["mons"].items():
        body += f"noncomputable def bn{dl} : Nat := {hx(d['Bn'][dl])}\n"
        kind, plan = d["plans"][dl]
        if kind == "mul":
            for nm, x in zip(("ka", "ma", "kb", "mb"), plan):
                body += f"noncomputable def {nm}{dl} : Nat := {hx(x)}\n"
            body += (f"noncomputable def sp{dl} (x : Nat) : Nat :=\n"
                     f"  Nat.land (Nat.mul (Nat.land (Nat.mul x ka{dl}) ma{dl}) kb{dl}) mb{dl}\n")
        elif kind == "pdep":
            for i, (mv, sh) in enumerate(plan):
                body += f"noncomputable def mv{dl}_{i} : Nat := {hx(mv)}\n"
            term = "x"
            for i, (mv, sh) in enumerate(plan):
                term = f"CAP.Wsos.stage mv{dl}_{i} {sh} ({term})" if term != "x" else f"CAP.Wsos.stage mv{dl}_{i} {sh} x"
            body += f"noncomputable def sp{dl} (x : Nat) : Nat := {term}\n"
        else:
            body += f"noncomputable def ps{dl} : List Nat := {lst(str(P.W * slot(e)) for e in mons)}\n"
            body += f"noncomputable def sp{dl} (x : Nat) : Nat := CAP.Wsos.spreadDot {P.w0} (CAP.mask {P.w0}) ps{dl} x 0\n"
    T = d["tables"]
    body += (f"\n/-- The data of the certificate that belong to classes, to pairs of classes and to shares. -/\n"
             f"noncomputable def cert : CAP.Wsos.Cert :=\n  CAP.Wsos.Cert.ofLists {q} {lst(str(x) for x in T['n'])}\n"
             f"    {lst(f'⟨{b.rho}, {b.cp}, {b.cn}⟩' for b in T['box'])}\n"
             f"    {lst(hx(x) for x in T['H'])}\n    {lst(hx(x) for x in T['p'])}\n"
             f"    {lst(f'gram{a}' for a in range(q))}\n    {lst(str(x) for x in T['last'])}\n")
    gen_lit = lambda g: "⟨%d, %s⟩" % (g.deg, lst(f"⟨{hx(tm.cp)}, {hx(tm.cn)}, {tm.e1}, {tm.e2}, {tm.e3}⟩" for tm in g.terms))
    sg_lit = lambda S: (f"⟨⟨{S.pp.n}, {S.pp.W}, {S.pp.aH}, {S.pp.V}, {S.pp.s}, {hx(S.pp.off)}, {S.pp.st}⟩, {hx(S.Pp)}, "
                        f"{hx(S.c0)}, {lst(hx(c) for c in S.cuts)}, {hx(S.den)}⟩")
    body += (f"\n/-- The domain of the certificate as the source declares it: the interval of every pair type\n"
             f"`[(lp - ln) / ld, (hp - hn) / hd]`, and the further inequalities of the triple types. -/\n"
             f"noncomputable def dom : CAP.Wsos.Dom :=\n  CAP.Wsos.Dom.ofLists {q}\n"
             f"    {lst(f'⟨{I.lp}, {I.ln}, {I.ld}, {I.hp}, {I.hn}, {I.hd}⟩' for I in T['iv'])}\n"
             f"    {lst('⟨%d, %d, %d, %s⟩' % (X.a, X.b, X.c, lst(gen_lit(g) for g in X.gens)) for X in T['cuts'])}\n"
             f"\n/-- The scale of the pair polynomials: the pair polynomial is `Hs / 2 ^ sP`. -/\n"
             f"noncomputable def sP : Nat := {d['sP']}\n"
             f"\n/-- The witnesses of the sign conditions of the pair types. -/\n"
             f"noncomputable def signs : List CAP.Wsos.Sign :=\n  {lst(sg_lit(S) for S in d['signs'])}\n"
             f"noncomputable def sign (a b : Nat) : CAP.Wsos.Sign := CAP.Wsos.signOf {q} signs a b\n"
             f"theorem signs_ok : CAP.Wsos.signsOk params cert dom sP sign = true := by\n  decide +kernel\n")
    textC = (E.imports(["CAP.Wsos.CertKernel", "CAP.Transport.Hex"])
             + E.HEADER.format(doc=f"# T8: parameters, rooted blocks, placement of the columns and the data of the certificate {d['name']}", generator=GEN)
             + "set_option maxRecDepth 10000000\n\n" + E.SECTION + f"\nnamespace T8N.{name}\n\n" + body + f"\nend T8N.{name}\n")
    with open(os.path.join(out, name + "C.lean"), "w") as f:
        f.write(textC)
    body = ""
    for pr in d["protos"]:
        tn = "".join(str(x) for x in pr["type"])
        a, b, c = pr["type"]
        ws = []
        for j, (gens, dl, r, cd, mul) in enumerate(pr["weights"]):
            body += f"noncomputable def cd{tn}_{j} : Nat := {hx(cd)}\n"
            gs = lst(gen_lit(g) for g in gens)
            ws.append(f"⟨{gs}, {dl}, {r}, fun i => sp{dl} (CAP.Wsos.colAt {d['P'].w0} bn{dl} cd{tn}_{j} i), {hx(mul)}⟩")
        body += (f"noncomputable def x{tn} : CAP.Wsos.TyX where\n  a := {a}\n  b := {b}\n  c := {c}\n"
                 f"  weights := {lst(ws)}\n  c2p := {hx(pr['c2p'])}\n  c2n := {hx(pr['c2n'])}\n"
                 f"  Np := {hx(pr['Np'])}\n  Nn := {hx(pr['Nn'])}\n"
                 f"theorem ok{tn} : CAP.Wsos.checkTy params (CAP.Wsos.tyOf cert x{tn}) = true := by\n  decide +kernel\n\n")
    tns = ["".join(str(x) for x in pr["type"]) for pr in d["protos"]]
    body += (f"/-- The triple types of the certificate. -/\n"
             f"noncomputable def xs : List CAP.Wsos.TyX := {lst('x' + tn for tn in tns)}\n\n"
             f"/-- The domain of the checker contains the domain of the source. -/\n"
             f"theorem dom_ok : CAP.Wsos.domOk params cert dom xs = true := by\n  decide +kernel\n\n"
             f"/-- A common multiple of the products of the multiplicities of the triple types. -/\n"
             f"noncomputable def cmul : Nat := {hx(d['M'])}\n\n"
             f"/-- The bound of the certificate exceeds `{TARGET[0]} / {TARGET[1]}`. -/\n"
             f"theorem bound_ok : CAP.Wsos.boundOk params cert xs sP cmul {TARGET[0]} {TARGET[1]} = true := by\n  decide +kernel\n\n")
    iv_lit = lambda I: f"⟨{hx(I.lp)}, {hx(I.ln)}, {hx(I.ld)}, {hx(I.hp)}, {hx(I.hn)}, {hx(I.hd)}⟩"
    for k, c in enumerate(claims):
        body += (f"/-- The claim `{c['name']}` of the source: the interval of every pair type, the witnesses of the cap\n"
                 f"bounds and of the support cuts, and the separation bound. -/\n"
                 f"noncomputable def claim{k} : CAP.Wsos.Claim :=\n  CAP.Wsos.Claim.ofLists {q}\n"
                 f"    {lst(iv_lit(I) for I in c['K'])}\n"
                 f"    {lst(f'⟨{w.kind}, {w.w1}, {w.w2}, {hx(w.lp)}, {hx(w.lq)}⟩' for w in c['cap'])}\n"
                 f"    {lst(f'⟨{w.root}, {w.w1}, {w.w2}, {hx(w.kap)}, {hx(w.B)}, {hx(w.G)}, {hx(w.ap)}, {hx(w.aq)}⟩' for w in c['sup'])}\n"
                 f"    {c['tp']} {c['tq']}\n\n"
                 f"/-- The domain of the certificate contains the claim: the conditions (D1) and (D2) of the source. -/\n"
                 f"theorem claim{k}_ok : CAP.Wsos.claimOk params cert dom claim{k} = true := by\n  decide +kernel\n\n")
    text = (E.imports(["CAP.Wsos.CertKernel", name + "C", "CAP.Transport.Hex"])
            + E.HEADER.format(doc=f"# T8: the triple types of the certificate {d['name']}", generator=GEN)
            + "set_option maxRecDepth 10000000\n\n" + E.SECTION + f"\nnamespace T8N.{name}\n\n" + body + f"end T8N.{name}\n")
    with open(os.path.join(out, name + ".lean"), "w") as f:
        f.write(text)
    return {name + "C": len(textC), name: len(text)}


def statement(entries):
    """The statement module of a list of certificates. For every certificate it contains the statements of
    the leaves (`GramHolds` for every rooted block, `TyHolds` for every triple type), the hypotheses of
    the theorem of the schema (`holds : CAP.Wsos.CertHolds params cert xs`), the sign conditions
    (`minorant`), and the theorem of the certificate (`energy`): the energy of points of the sphere in the
    domain that the source declares exceeds the target. `entries` are dictionaries with the name of the
    module, `D`, `d`, the number of classes, the number of points and the names of the triple types. The
    module ends with the axioms of the theorem of every certificate."""
    imports = ["CAP.Wsos.Claims", "CAP.Wsos.Layout"] + [e["module"] for e in entries]
    body = ""
    for e in entries:
        ns = f"T8N.{e['module']}"
        q, d = e["q"], e["d"]
        body += (f"namespace {ns}\n\n"
                 f"theorem layout : CAP.Wsos.LayoutInj params.D params.k1 params.k2 := CAP.Wsos.layoutInj_{e['D']}\n")
        for a in range(q):
            for k in range(d + 1):
                body += (f"theorem gramS{a}_{k} : CAP.Wsos.GramHolds params {d - k} y{a}_{k} g{a}_{k} := "
                         f"CAP.Wsos.gramOk_holds gram{a}_{k}\n")
        for tn in e["types"]:
            body += (f"theorem lam{tn} : CAP.Wsos.TyHolds params (CAP.Wsos.tyOf cert x{tn}) := "
                     f"CAP.Wsos.checkTy_holds layout ok{tn}\n")
        chain = "CAP.Wsos.tyAll_nil params cert"
        for tn in reversed(e["types"]):
            chain = f"CAP.Wsos.tyAll_cons lam{tn} ({chain})"
        cases = ""
        for a in range(q):
            ys = lst(f"y{a}_{k}" for k in range(d + 1))
            gs = ", ".join(f"gramS{a}_{k}" for k in range(d + 1))
            cases += f"    · exact CAP.Wsos.gram_of_all (ys := {ys}) ⟨{gs}, trivial⟩\n"
        body += (f"\nset_option synthInstance.maxSize 4096 in\n"
                 f"/-- The hypotheses of the theorem of the schema on the data of the certificate. -/\n"
                 f"theorem holds : CAP.Wsos.CertHolds params cert xs where\n"
                 f"  deg := by decide +kernel\n  gramLen := by decide +kernel\n"
                 f"  gram := by\n    intro a ha\n    have ha' : a < {q} := ha\n    interval_cases a\n{cases}"
                 f"  last := by decide +kernel\n  ty := {chain}\n  cover := by decide +kernel\n\n"
                 f"/-- The sign conditions: on the interval of every pair type the pair polynomial is at most the potential. -/\n"
                 f"theorem minorant : CAP.Wsos.Minorant params cert dom sP := CAP.Wsos.minorant_of_signs signs_ok\n\n"
                 f"/-- **The theorem of the certificate.** For {e['N']} points of the unit sphere of `ℝ⁴` with classes, in the domain\n"
                 f"that the source declares (the inner product of every pair lies in the interval of its pair type, and the\n"
                 f"inner products of every triple satisfy the inequalities of `dom.cuts` for its triple type), the energy\n"
                 f"`∑ i < j, 1 / ‖x i - x j‖ ^ 2` exceeds `{TARGET[0]} / {TARGET[1]}`. -/\n"
                 f"theorem energy {{cls : Fin {e['N']} → ℕ}} {{x : Fin {e['N']} → EuclideanSpace ℝ (Fin 4)}}\n"
                 f"    (hS : CAP.Wsos.InSource params.q cert dom cls x) :\n"
                 f"    ({TARGET[0]} : ℝ) / {TARGET[1]} < ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 :=\n"
                 f"  CAP.Wsos.energy_gt_fin holds dom_ok minorant bound_ok hS\n")
        for k, c in enumerate(e.get("claims", [])):
            body += (f"\n/-- **The theorem of the claim `{c['name']}`.** For {e['N']} points of the unit sphere of `ℝ⁴` with classes such\n"
                     f"that the inner product of every pair of distinct points lies in the interval of its pair type in the claim,\n"
                     f"the energy exceeds `{TARGET[0]} / {TARGET[1]}`. -/\n"
                     f"theorem energy_claim{k} {{cls : Fin {e['N']} → ℕ}} {{x : Fin {e['N']} → EuclideanSpace ℝ (Fin 4)}}\n"
                     f"    (hC : CAP.Wsos.InClaim params.q cert claim{k}.K cls x) :\n"
                     f"    ({TARGET[0]} : ℝ) / {TARGET[1]} < ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 :=\n"
                     f"  energy (CAP.Wsos.inSource_of_claim claim{k}_ok hC)\n")
        body += f"\nend {ns}\n\n"
    for e in entries:
        for name in [f"T8N.{e['module']}.energy"] + [f"T8N.{e['module']}.energy_claim{k}" for k in range(len(e.get("claims", [])))]:
            body += (f"/-- info: '{name}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
                     f"#guard_msgs in\n#print axioms {name}\n")
    return (E.imports(imports) + E.HEADER.format(
        doc="# T8: the theorems of typed certificates: a bound for the energy on the domain of the source", generator=GEN)
        + E.SECTION + "\n" + body)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("certificate"); ap.add_argument("out"); ap.add_argument("name")
    ap.add_argument("--bits", type=int, default=32)
    ap.add_argument("--root-bits", type=int, default=44)
    ap.add_argument("--box-bits", type=int, default=8)
    ap.add_argument("--spread", choices=["mul", "pdep", "dot"], default="mul")
    ap.add_argument("--no-check", action="store_true", help="do not run the reference of the checker")
    ap.add_argument("--claims", default=None, help="a file with the claims of the source that the certificate serves")
    ap.add_argument("--untyped", action="store_true",
                    help="the certificate has the symmetrized format of the cell L0; it is read as a typed certificate with one class")
    a = ap.parse_args()
    log = lambda *x: print(*x, file=sys.stderr, flush=True)
    t0 = time.time()
    obj = None
    if a.untyped:
        from . import s3n9_l0
        obj = s3n9_l0.typed(a.certificate)
    tu = time.time()
    form, rec = B.convert(a.certificate, a.bits, a.root_bits, a.box_bits, obj=obj)
    t1 = time.time()
    d = build(form, a.spread)
    t2 = time.time()
    wholecheck(d)
    tc = time.time()
    claims = [make_claim(d, *c) for c in read_claims(a.claims)] if a.claims else []
    tw = time.time()
    if not a.no_check:
        selfcheck(d, log)
    t3 = time.time()
    sizes = emit(d, a.out, a.name, claims)
    P = d["P"]
    info = {k: rec[k] for k in ("name", "D", "class_sizes", "triple_types", "weights", "columns", "entries", "zero_columns",
                                "root_columns", "bound_source", "bound_normal_form", "margin_normal_form", "loss", "valid",
                                "coefficient_bits", "source_bytes")}
    info.update(module=a.name, q=P.q, d=P.d, N=sum(form["n"]), types=["".join(str(x) for x in pr["type"]) for pr in d["protos"]])
    sg = [S for S in d["signs"] if S.den]
    info.update(sign_conditions=len(sg), sign_pieces=sum(len(S.cuts) + 1 for S in sg),
                sign_bits=max((S.pp.V for S in sg), default=0), share_scale=d["sP"], common_multiple=d["M"],
                cuts_hypotheses=sum(len(X.gens) for X in d["tables"]["cuts"]),
                cut_families={f"{fam}:{kind}": v for (fam, kind), v in d["cut_families"].items()},
                bound=float(d["bound"]), whole_s=round(tc - t2, 2), claims_s=round(tw - tc, 2),
                claims=[dict(name=c["name"], cap_bounds=c["cap_bounds"], support_cuts=c["support_cuts"],
                             witnesses=len(c["sup"])) for c in claims])
    info.update(W=P.W, slots=P.slots, k1=P.k1, k2=P.k2, bound_bits=d["bound_bits"], wP=P.wP, wN=P.wN, wG=P.wG, spread=a.spread,
                placement={str(dl): kind for dl, (kind, _) in d["plans"].items()}, files=sizes,
                convert_s=round(t1 - t0, 2), untyped=a.untyped, untyped_s=round(tu - t0, 2),
                build_s=round(t2 - t1, 2), reference_s=round(t3 - tw, 2),
                emit_s=round(time.time() - t3, 2))
    print(json.dumps(info))
