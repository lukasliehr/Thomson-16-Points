"""Reference of the checkers `N11/ParallelResearch1/Circ/Kernel.lean`: typed three-point certificates on the
two-sphere.

Every function of this file has the name and the arguments of a definition of the Lean file and computes the
same natural numbers, step by step. The functions that the Lean file takes from `CAP/Wsos/Kernel.lean`,
`Cert.lean` and `CertKernel.lean` are taken here from their reference `certgen/wsos.py` (`K`), and the test of
a piece of a sign condition from `certgen/unipos.py` (`U`).

What differs from the checker of the typed certificates of T8 (`certgen/wsos.py`):
* the kernels of the circle, `R (k + 1) = c R k A - W R (k - 1)` with `c = 1` for `k = 0` and `c = 2`
  otherwise, without the factors `d! / k!` (`qnext2`, `rootedVal2`, `rhoL2`, `bound2`, `check_ty2`);
* the root of a rooted block has the index class `Q = q - 1`, which no point has (`shareOf2`, `rootDiag2`);
* a pair type has a polynomial `pen` of degree two, and its sign condition is
  `K + pen <= (2 - 2 t)^(-1/2)` on its interval (`signOk2`).
"""
from dataclasses import dataclass, field
from fractions import Fraction
from typing import List

from certgen import unipos as U
from certgen import wsos as K
from certgen.packed import slot


def pred(n):
    return n - 1 if n else 0


# ----- the rooted forms with the kernels of the circle ------------------------------------------

def qnext2(pM, mM, Ah, Wh, k, prev, cur):
    return K.subM(pM, mM, (1 if k == 0 else 2) * K.mulM(mM, Ah, cur), K.mulM(mM, Wh, prev)) & mM


def ql2(pM, mM, Ah, Wh, n, k, prev, cur):
    out = []
    for _ in range(n):
        out.append(cur)
        prev, cur = cur, qnext2(pM, mM, Ah, Wh, k, prev, cur)
        k += 1
    return out


def qlist2(P, pM, mM, w1, w2, w3):
    E2 = 1 << (2 * P.m)
    Ah = K.subM(pM, mM, w3 << P.m, K.mulM(mM, w1, w2)) & mM
    Wh = K.mulM(mM, K.subM(pM, mM, E2, K.mulM(mM, w1, w1)), K.subM(pM, mM, E2, K.mulM(mM, w2, w2)))
    return ql2(pM, mM, Ah, Wh, P.d + 1, 0, 0, 1)


def rootedVal2(P, pM, mM, R, w1, w2, w3, pw1, pw2):
    return K.rootedGo(P, pM, mM, pw1, pw2, R.b, R.c, R.gram, qlist2(P, pM, mM, w1, w2, w3), K.rep(P.d + 1, 1), P.d, 0)


# ----- the bound for the coefficients ------------------------------------------------------------

def rhoL2(n, k, prev, cur):
    out = []
    for _ in range(n):
        out.append(cur)
        prev, cur = cur, (1 if k == 0 else 2) * cur + prev
        k += 1
    return out


def nRooted2(P):
    return K.kSum(rhoL2(P.d + 1, 0, 0, 1), P.d, 0, 0) << (pred(P.wG) + P.m * P.D)


def bound2(P, T, sp, sn):
    m1, m2, m3 = T.s1.mult, T.s2.mult, T.s3.mult
    lam = m2 * m3 * K.nShare(P, T.s1) + m1 * m3 * K.nShare(P, T.s2) + m1 * m2 * K.nShare(P, T.s3)
    lam = lam + ((2 * (m1 * m2 * m3) * (3 * nRooted2(P))) << P.aF)
    return ((lam + T.c2p + T.c2n + K.nWeightsGo(P, T.weights, 0)) << P.D) + (sp + sn) * 3 ** P.D


# ----- the checker of a triple type ---------------------------------------------------------------

from gmpy2 import mpz

def residual2(P, T):
    """The number of the residual modulo `2^M` (not reduced)."""
    M = P.W * P.slots
    pM = mpz(1) << M
    mM = pM - 1
    sX, sY, sZ = P.W, P.W * P.k1, P.W * P.k2
    u, v, t = K.aff(pM, mM, T.bu, 1 << sX), K.aff(pM, mM, T.bv, 1 << sY), K.aff(pM, mM, T.bt, 1 << sZ)
    pu, pv, pt = K.pows(mM, u, P.D + 1, 1), K.pows(mM, v, P.D + 1, 1), K.pows(mM, t, P.D + 1, 1)
    m1, m2, m3 = T.s1.mult, T.s2.mult, T.s3.mult
    sh = ((m2 * m3) * K.shareVal(P, pM, mM, 1, T.s1, u, pu) + (m1 * m3) * K.shareVal(P, pM, mM, 1, T.s2, v, pv)
          + (m1 * m2) * K.shareVal(P, pM, mM, 1, T.s3, t, pt))
    ro = (rootedVal2(P, pM, mM, T.r1, u, v, t, pu, pv) + rootedVal2(P, pM, mM, T.r2, u, t, v, pu, pt)
          + rootedVal2(P, pM, mM, T.r3, v, t, u, pv, pt))
    monos = K.monoGo(sX, sY, sZ, P.d + 1, 1, 1, 1)
    we = K.weightsGo(P, pM, mM, u, v, t, monos, T.weights, 0)
    return K.subM(pM, mM, sh + T.c2n, (((2 * (m1 * m2 * m3)) * (ro & mM)) << P.aF) + T.c2p + we)


def check_ty2(P, T):
    M = P.W * P.slots
    pM = 1 << M
    mM = pM - 1
    sp, sn = K.chebSum(P, T.Np), K.chebSum(P, T.Nn)
    if not K.flags(P, T):
        return False
    if not bound2(P, T, sp, sn) < (1 << pred(P.W)):
        return False
    lhs = (residual2(P, T) << P.D) & mM
    rhs = K.subM(pM, mM, K.chebVal(P, pM, mM, T.Np), K.chebVal(P, pM, mM, T.Nn)) & mM
    return lhs == rhs and sp + sn <= 2 * (T.Np & K.mask(P.wN))


# ----- the record of a triple type ----------------------------------------------------------------

def shareOf2(Q, C, a, b, c):
    if c == C.last(a, b):
        return K.Share(K.mult(C, a, b, c), C.H(a, b), K.tab(lambda x: C.p(a, b, x), c), K.tab(lambda x: K.mult(C, a, b, x), c),
                       [K.RootUse(C.gram(a), Q, b), K.RootUse(C.gram(b), Q, a)])
    return K.Share(1, C.p(a, b, c))


def tyOf2(Q, C, X):
    return K.Ty(C.box(X.a, X.b), C.box(X.a, X.c), C.box(X.b, X.c), shareOf2(Q, C, X.a, X.b, X.c),
                shareOf2(Q, C, X.a, X.c, X.b), shareOf2(Q, C, X.b, X.c, X.a), K.Rooted(C.gram(X.a), X.b, X.c),
                K.Rooted(C.gram(X.b), X.a, X.c), K.Rooted(C.gram(X.c), X.a, X.b), X.weights, X.c2p, X.c2n, X.Np, X.Nn)


# ----- the bound ------------------------------------------------------------------------------------

def rootDiag2(P, C, a):
    N = P.q * (P.d + 1)
    Q = pred(P.q)
    return K.linGo(P.wG, K.mask(P.wG), P.d + 1, P.wG * N, [1] * (P.d + 1),
                   K.hd(C.gram(a)) >> (P.wG * (Q * (P.d + 1) + N * (Q * (P.d + 1)))), 0)


def bR2(P, M):
    return (6 * M) << (P.aF + 2 * P.m * P.d)


def boundSides2(P, C, xs, sP, M, tp, tq):
    left = ((6 * M) << (P.m * P.D + P.aP + sP)) * tp + tq * (
        K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2n, a, b, c), P.q)
        + bR2(P, M) * K.sumN(lambda a: C.n(a) * rootDiag2(P, C, a), P.q))
    right = tq * (K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2p, a, b, c), P.q)
                  + bR2(P, M) * K.sumN(lambda a: C.n(a) * K.rootNeg(P), P.q))
    return left, right


def boundOk2(P, C, xs, sP, M, tp, tq):
    if not (1 <= M and 1 <= tq and K.all3N(lambda a, b, c: K.divOk(C, xs, M, a, b, c), P.q)):
        return False
    left, right = boundSides2(P, C, xs, sP, M, tp, tq)
    return left < right


def boundValue2(P, C, xs, sP, M):
    """The bound of the certificate as a fraction (not part of the checker)."""
    left, right = boundSides2(P, C, xs, sP, M, 0, 1)
    return Fraction(right - left, (6 * M) << (P.m * P.D + P.aP + sP))


# ----- the sign conditions ---------------------------------------------------------------------------

@dataclass
class Pen:
    """`Dn * pen(t) = (a0p - a0n) + (a1p - a1n) t + (a2p - a2n) t^2`."""
    a0p: int = 0
    a0n: int = 0
    a1p: int = 0
    a1n: int = 0
    a2p: int = 0
    a2n: int = 0


@dataclass
class Sign2:
    pp: U.Params
    Hp: int
    sc: int
    pen: Pen
    lam0: int
    cuts: List[int] = field(default_factory=list)


def penP(p, j):
    return p.a0p if j == 0 else p.a1p if j == 1 else p.a2p if j == 2 else 0


def penN(p, j):
    return p.a0n if j == 0 else p.a1n if j == 1 else p.a2n if j == 2 else 0


def linkAt2(P, H, S, j):
    return (slot(S.pp.W, S.Hp, j) + S.sc * (1 << pred(P.wP)) + penN(S.pen, j)
            == S.sc * slot(P.wP, H, j) + penP(S.pen, j) + (1 << pred(S.pp.aH)))


def negOk(pp, Hp, lk, lk1):
    Sp, Sn = U.horner(pp, pp.V, Hp, lk, lk1)
    S1p, S1n = U.horner(pp, 0, Hp, lk, lk1)
    G = 1 << max(pp.V - 1, 0)
    return S1p < G and S1n < G and U.ge_test(pp.V, 2 * pp.D + 2, Sn, Sp)


def cutsGo2(pp, Hp, Dn, cuts, prev):
    for c in cuts:
        lam = c // 2
        if not lam < prev:
            return False
        if not (U.interval_ok(pp, Hp, Dn, prev, lam) if c % 2 == 0 else negOk(pp, Hp, prev, lam)):
            return False
        prev = lam
    return True


def lastCut2(cuts, prev):
    return cuts[-1] // 2 if cuts else prev


def signOk2(P, sP, H, I, S):
    E = 1 << S.pp.s
    return (1 <= S.pp.V and 2 * S.pp.D == P.D and 1 <= S.sc and 1 <= I.ld and 1 <= I.hd
            and K.allN(lambda j: linkAt2(P, H, S, j), P.D + 1)
            and cutsGo2(S.pp, S.Hp, (1 << sP) * S.sc, S.cuts, S.lam0)
            and E * (I.ld + I.ln) <= S.lam0 * I.ld + E * I.lp
            and lastCut2(S.cuts, S.lam0) * I.hd + E * I.hp < E * (I.hd + I.hn))


def signsOk2(P, C, Dm, sP, sg):
    return K.all2N(lambda a, b: b < a or K.pcnt(C, a, b) == 0 or signOk2(P, sP, C.H(a, b), Dm.iv(a, b), sg(a, b)), P.q)


def penZero(p):
    return p.a0p == 0 and p.a0n == 0 and p.a1p == 0 and p.a1n == 0 and p.a2p == 0 and p.a2n == 0


def pensZero(l):
    return all(penZero(S.pen) for S in l)


NOSIGN = Sign2(U.Params(0, 0, 0, 0, 0), 0, 0, Pen(), 0, [])


def signOf2(q, l, a, b):
    i = a * q + b
    return l[i] if i < len(l) else NOSIGN


# ----- the tables --------------------------------------------------------------------------------------

def tablesOk(P, C, xs):
    q = P.q
    Q = pred(q)
    if not (1 <= q and C.n(Q) == 0 and all(len(C.gram(a)) == P.d + 1 for a in range(Q))):
        return False
    for a in range(q):
        for b in range(a, q):
            l = C.last(a, b)
            if not (l < q and 0 < K.mult(C, a, b, l) and all(x <= l or K.mult(C, a, b, x) == 0 for x in range(q))):
                return False
    for a in range(q):
        for b in range(a, q):
            for c in range(b, q):
                if (K.mult(C, b, c, a) > 0 and K.mult(C, a, c, b) > 0 and K.mult(C, a, b, c) > 0
                        and not K.hasX(a, b, c, xs)):
                    return False
    return True


# ----- tables in rows, and checks over lists ----------------------------------------------------------

def nthRow(l, i):
    return l[i] if i < len(l) else []


def certOfRows(n, box, H, p, gram, last):
    return K.Cert(lambda x: K.nth(n, x), lambda a, b: K.nthB(nthRow(box, a), b), lambda a, b: K.nth(nthRow(H, a), b),
                  lambda a, b, c: K.nth(nthRow(nthRow(p, a), b), c), lambda a: K.nthL(gram, a),
                  lambda a, b: K.nth(nthRow(last, a), b))


def domOfRows(iv):
    return K.Dom(lambda a, b: K.nthI(nthRow(iv, a), b), [])


def signOfRows(l, a, b):
    row = nthRow(l, a)
    return row[b] if b < len(row) else NOSIGN


def pensZeroR(l):
    return all(pensZero(row) for row in l)


def constOfRows(t, a, b, c):
    return K.nth(nthRow(nthRow(t, a), b), c)


def tysOk(P, Q, C, l):
    return all(check_ty2(P, tyOf2(Q, C, X)) for X in l)


def gramRowOk(P, ys, n, gs):
    if len(ys) != len(gs):
        return False
    for y, g in zip(ys, gs):
        if not K.gramOk(P, n, y, g):
            return False
        n = pred(n)
    return True


def gramsOk(P, C, ys, Q):
    return all(gramRowOk(P, nthRow(ys, a), P.d, C.gram(a)) for a in range(Q))


def tmultK(C, a, b, c):
    return K.smult(C, a, b, c) * K.smult(C, a, c, b) * K.smult(C, b, c, a)


def cTerm3(C, cT, M, a, b, c):
    if K.cnt(C, a, b, c) == 0:
        return 0
    x, y, z = K.lo3(a, b, c), K.mid3(a, b, c), K.hi3(a, b, c)
    mu = tmultK(C, x, y, z)
    return K.cnt(C, a, b, c) * cT(x, y, z) * (M // mu if mu else 0)


def divOk3(C, M, a, b, c):
    mu = tmultK(C, K.lo3(a, b, c), K.mid3(a, b, c), K.hi3(a, b, c))
    return K.cnt(C, a, b, c) == 0 or (M % mu if mu else M) == 0


def constsOk(cP, cN, xs):
    return all(cP(X.a, X.b, X.c) == X.c2p and cN(X.a, X.b, X.c) == X.c2n for X in xs)


def boundSides3(P, C, cP, cN, sP, M, tp, tq):
    left = ((6 * M) << (P.m * P.D + P.aP + sP)) * tp + tq * (
        K.sum3N(lambda a, b, c: cTerm3(C, cN, M, a, b, c), P.q)
        + bR2(P, M) * K.sumN(lambda a: C.n(a) * rootDiag2(P, C, a), P.q))
    right = tq * (K.sum3N(lambda a, b, c: cTerm3(C, cP, M, a, b, c), P.q)
                  + bR2(P, M) * K.sumN(lambda a: C.n(a) * K.rootNeg(P), P.q))
    return left, right


def boundOk3(P, C, xs, cP, cN, sP, M, tp, tq):
    if not (1 <= M and 1 <= tq and constsOk(cP, cN, xs) and K.all3N(lambda a, b, c: divOk3(C, M, a, b, c), P.q)):
        return False
    left, right = boundSides3(P, C, cP, cN, sP, M, tp, tq)
    return left < right


# ----- the weights of a box certificate of degree 6 -------------------------------------------------------

def colAt(w0, Bn, cd, i):
    """Reference of `CAP.Wsos.colAt`."""
    wi = w0 * (i + 1)
    return ((cd >> (w0 * ((i * (i + 1)) // 2))) & K.mask(wi)) + (Bn - (Bn & K.mask(wi)))


def wOf(gens, delta, r, sp, w0, bn, cd, mul):
    return K.Weight(gens, delta, r, lambda i: sp(colAt(w0, bn, cd, i)), mul)


def stdW(Dm, w0, sp3, sp2, sp1, bn3, bn2, bn1, r3, r2, r1, a, b, c, cd, mul):
    n = K.nth
    return [wOf([], 3, r3, sp3, w0, bn3, n(cd, 0), n(mul, 0)),
            wOf([K.loGen(Dm.iv(a, b), 1, 0, 0)], 2, r2, sp2, w0, bn2, n(cd, 1), n(mul, 1)),
            wOf([K.hiGen(Dm.iv(a, b), 1, 0, 0)], 2, r2, sp2, w0, bn2, n(cd, 2), n(mul, 2)),
            wOf([K.loGen(Dm.iv(a, c), 0, 1, 0)], 2, r2, sp2, w0, bn2, n(cd, 3), n(mul, 3)),
            wOf([K.hiGen(Dm.iv(a, c), 0, 1, 0)], 2, r2, sp2, w0, bn2, n(cd, 4), n(mul, 4)),
            wOf([K.loGen(Dm.iv(b, c), 0, 0, 1)], 2, r2, sp2, w0, bn2, n(cd, 5), n(mul, 5)),
            wOf([K.hiGen(Dm.iv(b, c), 0, 0, 1)], 2, r2, sp2, w0, bn2, n(cd, 6), n(mul, 6)),
            wOf([K.detGen], 1, r1, sp1, w0, bn1, n(cd, 7), n(mul, 7))]


# ----- patterns of contact graphs (`Circ/GraphKernel.lean`) --------------------------------------------------

def tbit(g, i):
    return ((g >> i) & 1) == 1


def pairs(b):
    return (b * max(b - 1, 0)) // 2


def adjG(g, u, v):
    return tbit(g, pairs(v) + u) if u < v else tbit(g, pairs(u) + v)


def ivalBeq(I, J):
    return (I.lp, I.ln, I.ld, I.hp, I.hn, I.hd) == (J.lp, J.ln, J.ld, J.hp, J.hn, J.hd)


ivEdge = K.Ival(0, 2, 25, 73, 0, 100)
ivFar = K.Ival(0, 1, 1, 0, 2, 25)
ivFree = K.Ival(0, 1, 1, 73, 0, 100)


def patOk(N, k, g, q, C, Dm):
    """Reference of `N11.Circ.patOk`."""
    return (k < q and C.n(k) + k == N
            and K.allN(lambda c: c <= k or C.n(c) == 0, q)
            and K.allN(lambda a: C.n(a) == 1, k)
            and K.allN(lambda b: K.allN(lambda a: ivalBeq(Dm.iv(a, b), ivEdge if tbit(g, pairs(b) + a) else ivFar), b), k)
            and K.allN(lambda a: C.n(k) == 0 or ivalBeq(Dm.iv(a, k), ivFree), k)
            and (C.n(k) <= 1 or ivalBeq(Dm.iv(k, k), ivFree))
            and len(Dm.cuts) == 0)


def pattern_of(N, q, C, Dm):
    """`(k, g)` such that `patOk N k g q C Dm`, or `None` (not trusted: the kernel evaluates `patOk`)."""
    for k in range(q):
        if not (C.n(k) + k == N and all(C.n(a) == 1 for a in range(k))):
            continue
        g, ok = 0, True
        for b in range(k):
            for a in range(b):
                I = Dm.iv(a, b)
                if ivalBeq(I, ivEdge):
                    g |= 1 << (pairs(b) + a)
                elif not ivalBeq(I, ivFar):
                    ok = False
        if ok and patOk(N, k, g, q, C, Dm):
            return k, g
    return None
