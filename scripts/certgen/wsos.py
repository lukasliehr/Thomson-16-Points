"""Reference of the checker `CAP/Wsos/Kernel.lean`: the nonnegativity of a typed three-point form.

Every function of this file has the name and the arguments of a definition of the Lean file and
computes the same natural numbers, step by step. The Lean file states what is checked; in short:

* a polynomial in the coordinates `x, y, z` of a box is the number `P(2^W, 2^(W k1), 2^(W k2))`
  modulo `2^M`, `M = W * slots`;
* `check_ty` forms this number for
  `Rhat = Lambda - c - sum_weights mul * g * sum_i xi_i^2`, where `Lambda` is built from the shares
  and the rooted forms of the data, and compares `2^D * Rhat` with the number of a combination
  `sum_k (Np_k - Nn_k) T_k1(x) T_k2(y) T_k3(z)` of Chebyshev polynomials;
* it tests `sum_k (Np_k + Nn_k) <= 2 * Np_0`, a bound for the coefficients of all polynomials, and
  the degrees.

The data of a type are the objects of the classes below. Columns are not data of the checker: a
weight has a function `col` from the index of a column to a number, and the checker uses only the
bits of `col i` at the places of the monomials of degree at most `delta` (`allowed`).
"""
from dataclasses import dataclass, field
from typing import Callable, List


def mask(w):
    return (1 << w) - 1


@dataclass
class Params:
    W: int          # width of a slot
    k1: int         # the slot of x^a y^b z^c is a + k1 b + k2 c
    k2: int
    slots: int      # M = W * slots
    D: int          # total degree
    d: int          # D = 2 d
    m: int          # u = (rho x + cp - cn) / 2^m
    q: int          # number of classes
    rb: int         # width of an entry of a factor of a rooted block (bias 2^(rb-1)); used by gramOk only
    wG: int         # width of an entry of the Gram matrix of a rooted block (bias 2^(wG-1))
    wP: int         # width of a coefficient of a pair polynomial or share (bias 2^(wP-1))
    w0: int         # width of an entry of a column (bias 2^(w0-1))
    wN: int         # width of a coefficient of the Chebyshev combination
    aP: int         # the shares are multiplied by 2^aP
    aF: int         # the rooted forms are multiplied by 2^aF


@dataclass
class Box:
    rho: int
    cp: int
    cn: int


@dataclass
class Term:
    cp: int
    cn: int
    e1: int
    e2: int
    e3: int


@dataclass
class Gen:
    deg: int
    terms: List[Term]


@dataclass
class Weight:
    gens: List[Gen]
    delta: int
    r: int
    col: Callable[[int], int]
    mul: int


@dataclass
class RootUse:
    gram: List[int]
    self: int
    other: int


@dataclass
class Share:
    mult: int
    pos: int
    negs: List[int] = field(default_factory=list)
    negm: List[int] = field(default_factory=list)
    roots: List[RootUse] = field(default_factory=list)


@dataclass
class Rooted:
    gram: List[int]
    b: int
    c: int


@dataclass
class Ty:
    bu: Box
    bv: Box
    bt: Box
    s1: Share
    s2: Share
    s3: Share
    r1: Rooted
    r2: Rooted
    r3: Rooted
    weights: List[Weight]
    c2p: int
    c2n: int
    Np: int
    Nn: int


@dataclass
class Cert:
    """The data of a typed certificate that do not belong to a single triple type (`CAP/Wsos/Cert.lean`)."""
    n: Callable[[int], int]
    box: Callable[[int, int], Box]
    H: Callable[[int, int], int]
    p: Callable[[int, int, int], int]
    gram: Callable[[int], List[int]]
    last: Callable[[int, int], int]


@dataclass
class TyX:
    a: int
    b: int
    c: int
    weights: List[Weight]
    c2p: int
    c2n: int
    Np: int
    Nn: int


# ----- arithmetic modulo 2^M ------------------------------------------------------------------

def subM(pM, mM, a, b):
    return a + pM - (b & mM)


def mulM(mM, a, b):
    return (a * b) & mM


def hd(l):
    return l[0] if l else 0


def tl(l):
    return l[1:]


def lsum(l):
    return sum(l)


def nth(l, i):
    return l[i] if i < len(l) else 0


def pows(mM, w, n, cur):
    out = []
    for _ in range(n):
        out.append(cur)
        cur = mulM(mM, cur, w)
    return out


def hl(m, n, pw, s):
    out = []
    for _ in range(n):
        out.append(hd(pw) << s)
        pw = tl(pw)
        s = max(s - m, 0)
    return out


def dot(w, mw, bs, Cr, U):
    for b in bs:
        U = U + (Cr & mw) * b
        Cr = Cr >> w
    return U


def dsum(w, mw, n, Cr, U):
    for _ in range(n):
        U = U + (Cr & mw)
        Cr = Cr >> w
    return U


def bias(w, h):
    return lsum(h) << (w - 1 if w else 0)


def aff(pM, mM, b, X):
    return subM(pM, mM, b.rho * X + b.cp, b.cn) & mM


def facts(d):
    """`[d!/0!, d!/1!, ..., d!/d!]`."""
    g, acc, k = 1, [1], d
    for _ in range(d):
        g = g * k
        acc = [g] + acc
        k = k - 1
    return acc


# ----- the rooted forms ----------------------------------------------------------------------
#
# The rooted block of a root and of `k` is the matrix `G / 4^sF` with the integer matrix `G = Y Y^T`
# (`gramOk`). The entry `((b, i), (c, j))` of `G` is the slot `(b (n + 1) + i) + N (c (n + 1) + j)` of
# width `wG` of one number, `n = d - k`, `N = q (n + 1)`, with the bias `2^(wG - 1)`.

def bilGo(wG, mG, pM, mM, h1, b1, zN, h2, Gr, U):
    """`U + sum_j h2_j * sum_i (slot_{i,j} - bias) h1_i`; row `j` starts at the bit `zN * j` of `Gr`."""
    for hj in h2:
        U = U + mulM(mM, hj, subM(pM, mM, dot(wG, mG, h1, Gr, 0), b1))
        Gr = Gr >> zN
    return U


def bil(P, pM, mM, G, n, b, c, h1, h2):
    return bilGo(P.wG, mask(P.wG), pM, mM, h1, bias(P.wG, h1), P.wG * (P.q * (n + 1)), h2,
                 G >> (P.wG * (b * (n + 1) + (P.q * (n + 1)) * (c * (n + 1)))), 0)


def qnext(pM, mM, Ah, Wh, k, prev, cur):
    return subM(pM, mM, (2 * k + 1) * mulM(mM, Ah, cur), (k * k) * mulM(mM, Wh, prev)) & mM


def ql(pM, mM, Ah, Wh, n, k, prev, cur):
    out = []
    for _ in range(n):
        out.append(cur)
        prev, cur = cur, qnext(pM, mM, Ah, Wh, k, prev, cur)
        k += 1
    return out


def qlist(P, pM, mM, w1, w2, w3):
    E2 = 1 << (2 * P.m)
    Ah = subM(pM, mM, w3 << P.m, mulM(mM, w1, w2)) & mM
    Wh = mulM(mM, subM(pM, mM, E2, mulM(mM, w1, w1)), subM(pM, mM, E2, mulM(mM, w2, w2)))
    return ql(pM, mM, Ah, Wh, P.d + 1, 0, 0, 1)


def rootedGo(P, pM, mM, pw1, pw2, b, c, grams, qs, gs, n, S):
    for G in grams:
        h1 = hl(P.m, n + 1, pw1, P.m * n)
        h2 = hl(P.m, n + 1, pw2, P.m * n)
        S = S + hd(gs) * mulM(mM, hd(qs), bil(P, pM, mM, G, n, b, c, h1, h2) & mM)
        qs, gs, n = tl(qs), tl(gs), max(n - 1, 0)
    return S


def rootedVal(P, pM, mM, R, w1, w2, w3, pw1, pw2):
    return rootedGo(P, pM, mM, pw1, pw2, R.b, R.c, R.gram, qlist(P, pM, mM, w1, w2, w3), facts(P.d), P.d, 0)


# ----- the shares ------------------------------------------------------------------------------

def negsGo(wP, mP, h, negs, ms, U):
    for c in negs:
        U = U + hd(ms) * dot(wP, mP, h, c, 0)
        ms = tl(ms)
    return U


def linGo(wG, mG, cnt, zN, h, Gr, U):
    """`U + sum_j (sum of the `cnt` slots of row j) * h_j`."""
    for hj in h:
        U = U + dsum(wG, mG, cnt, Gr, 0) * hj
        Gr = Gr >> zN
    return U


def dGo(P, pM, mM, pw, Vh, b, grams, vk, n, S):
    for G in grams:
        h = hl(P.m, n + 1, pw, P.m * n)
        S = S + mulM(mM, vk, bil(P, pM, mM, G, n, b, b, h, h) & mM)
        vk, n = mulM(mM, vk, Vh), max(n - 1, 0)
    return S


def rootUseVal(P, pM, mM, w, pw, Ru):
    """`2 E^d sum_{i,j} G_0[(self, i), (other, j)] w^j + sum_k (E^2 - w^2)^k sum_{i,j} G_k[(other, i), (other, j)] w^(i+j)`,
    homogeneous of degree `D` in `w` and `E = 2^m`."""
    Vh = subM(pM, mM, 1 << (2 * P.m), mulM(mM, w, w)) & mM
    h = hl(P.m, P.d + 1, pw, P.m * P.d)
    N = P.q * (P.d + 1)
    lin = linGo(P.wG, mask(P.wG), P.d + 1, P.wG * N, h, hd(Ru.gram) >> (P.wG * (Ru.self * (P.d + 1) + N * (Ru.other * (P.d + 1)))), 0)
    first = subM(pM, mM, lin, ((P.d + 1) << (P.wG - 1)) * lsum(h))
    return ((first & mM) << (P.m * P.d + 1)) + dGo(P, pM, mM, pw, Vh, Ru.other, Ru.gram, 1, P.d, 0)


def rootsGo(P, pM, mM, w, pw, roots, U):
    for Ru in roots:
        U = U + (rootUseVal(P, pM, mM, w, pw, Ru) & mM)
    return U


def shareVal(P, pM, mM, fd, S, w, pw):
    """The numerator of a share, multiplied by `d!`: the share times `mult * d! * 2^(m D)` in the unit of the form."""
    mP = mask(P.wP)
    h = hl(P.m, P.D + 1, pw, P.m * P.D)
    bh = bias(P.wP, h)
    pos = dot(P.wP, mP, h, S.pos, 0) + lsum(S.negm) * bh
    neg = negsGo(P.wP, mP, h, S.negs, S.negm, bh)
    return subM(pM, mM, (fd * pos) << P.aP, ((fd * neg) << P.aP) + ((fd * rootsGo(P, pM, mM, w, pw, S.roots, 0)) << P.aF)) & mM


# ----- the weights -----------------------------------------------------------------------------

def powM(mM, w, e):
    out = 1
    for _ in range(e):
        out = mulM(mM, out, w)
    return out


def genGo(P, pM, mM, u, v, t, deg, terms, Pp, Nn):
    for tm in terms:
        mon = mulM(mM, mulM(mM, powM(mM, u, tm.e1), powM(mM, v, tm.e2)), powM(mM, t, tm.e3)) << (P.m * max(deg - (tm.e1 + tm.e2 + tm.e3), 0))
        Pp = Pp + tm.cp * mon
        Nn = Nn + tm.cn * mon
    return subM(pM, mM, Pp, Nn) & mM


def gensGo(P, pM, mM, u, v, t, gens, acc):
    for g in gens:
        acc = mulM(mM, acc, genGo(P, pM, mM, u, v, t, g.deg, g.terms, 0, 0))
    return acc


def monoGo(sX, sY, sZ, n, m1, m2, m3):
    out = []
    for _ in range(n):
        out.append(m3)
        a = (m1 << sX) + 1
        b = a + (m2 << sY)
        m1, m2, m3 = a, b, b + (m3 << sZ)
    return out


def absd(a, b):
    return max(a - b, 0) + max(b - a, 0)


def sqSum(allowed, beta, col, r):
    S = 0
    for i in range(r - 1, -1, -1):
        a = absd(col(i) & allowed, beta)
        S = S + a * a
    return S


def weightsGo(P, pM, mM, u, v, t, monos, weights, acc):
    m0, B0 = mask(P.w0), 1 << (P.w0 - 1)
    for w in weights:
        mono = nth(monos, w.delta)
        acc = acc + w.mul * mulM(mM, gensGo(P, pM, mM, u, v, t, w.gens, 1), sqSum(m0 * mono, B0 * mono, w.col, w.r))
    return acc


# ----- the Chebyshev combination ----------------------------------------------------------------

def chl(pM, mM, s, n, prev, cur):
    out = []
    for _ in range(n):
        out.append(prev)
        prev, cur = cur, subM(pM, mM, cur << s, prev) & mM
    return out


def dotC(w, mw, n, ts, Cr, U):
    for _ in range(n):
        U = U + (Cr & mw) * hd(ts)
        ts, Cr = tl(ts), Cr >> w
    return U


def chMid(w, mw, mM, tx, n, ty, Cr, U):
    for j in range(n - 1, -1, -1):
        U = U + mulM(mM, hd(ty), dotC(w, mw, j + 1, tx, Cr, 0))
        ty, Cr = tl(ty), Cr >> (w * (j + 1))
    return U


def chOut(w, mw, mM, tx, ty, n, tz, Cr, U):
    for j in range(n - 1, -1, -1):
        U = U + mulM(mM, hd(tz), chMid(w, mw, mM, tx, j + 1, ty, Cr, 0))
        tz, Cr = tl(tz), Cr >> (w * (((j + 1) * (j + 2)) // 2))
    return U


def rep(n, x):
    return [x] * n


def chebVal(P, pM, mM, N):
    sX, sY, sZ = P.W, P.W * P.k1, P.W * P.k2
    tx = chl(pM, mM, sX + 1, P.D + 1, 1, 1 << sX)
    ty = chl(pM, mM, sY + 1, P.D + 1, 1, 1 << sY)
    tz = chl(pM, mM, sZ + 1, P.D + 1, 1, 1 << sZ)
    return chOut(P.wN, mask(P.wN), mM, tx, ty, P.D + 1, tz, N, 0)


def nmon(dl):
    """The number of monomials of degree at most `dl` in three variables."""
    return ((dl + 1) * (dl + 2) * (dl + 3)) // 6


def chebSum(P, N):
    """The sum of the coefficients of a Chebyshev combination."""
    return dsum(P.wN, mask(P.wN), nmon(P.D), N, 0)


# ----- the bound for the coefficients -----------------------------------------------------------

def rhoL(n, k, prev, cur):
    out = []
    for _ in range(n):
        out.append(cur)
        prev, cur = cur, (2 * k + 1) * cur + (k * k) * prev
        k += 1
    return out


def kSum(fs, n, k, acc):
    """`acc + sum_k fs_k * 2^k * (n_k + 1)^2` with `n_k = d - k`."""
    for f in fs:
        acc = acc + f * (1 << k) * (n + 1) * (n + 1)
        n, k = max(n - 1, 0), k + 1
    return acc


def nRootUse(P):
    return 2 * (P.d + 1) * (P.d + 1) + kSum(rep(P.d + 1, 1), P.d, 0, 0)


def nShare(P, S):
    """Bound for the sum of the absolute values of the coefficients of `shareVal / d!`."""
    return ((((1 + lsum(S.negm)) * (P.D + 1)) << (P.wP - 1 + P.aP)) + ((len(S.roots) * nRootUse(P)) << (P.wG - 1 + P.aF))) << (P.m * P.D)


def zipMul(a, b):
    return [x * hd(b[i:]) for i, x in enumerate(a)]


def nRooted(P):
    return kSum(zipMul(facts(P.d), rhoL(P.d + 1, 0, 0, 1)), P.d, 0, 0) << (P.wG - 1 + P.m * P.D)


def nGen(P, g):
    return sum(tm.cp + tm.cn for tm in g.terms) << (P.m * g.deg)


def nWeightsGo(P, weights, acc):
    for w in weights:
        ng = 1
        for g in w.gens:
            ng = ng * nGen(P, g)
        nm = nmon(w.delta)
        acc = acc + w.mul * ng * w.r * ((nm * nm) << (2 * P.w0 - 2))
    return acc


def fact(n):
    out = 1
    for k in range(1, n + 1):
        out *= k
    return out


def bound(P, T, sp, sn):
    """Bound for the sum of the absolute values of the coefficients of `2^D Rhat` and of the
    Chebyshev combination; `sp`, `sn` are the sums of the digits of `Np`, `Nn`."""
    fd = fact(P.d)
    m1, m2, m3 = T.s1.mult, T.s2.mult, T.s3.mult
    lam = fd * (m2 * m3 * nShare(P, T.s1) + m1 * m3 * nShare(P, T.s2) + m1 * m2 * nShare(P, T.s3))
    lam = lam + ((2 * m1 * m2 * m3 * (3 * nRooted(P))) << P.aF)
    return ((lam + T.c2p + T.c2n + nWeightsGo(P, T.weights, 0)) << P.D) + (sp + sn) * 3 ** P.D


# ----- the flags --------------------------------------------------------------------------------

def boxOk(P, b):
    return 1 <= b.rho and b.rho + b.cp + b.cn <= (1 << P.m)


def genOk(g):
    return all(tm.e1 + tm.e2 + tm.e3 <= g.deg for tm in g.terms)


def weightOk(P, w):
    return all(genOk(g) for g in w.gens) and sum(g.deg for g in w.gens) + 2 * w.delta <= P.D


def paramsOk(P):
    return (1 <= P.k1 <= P.k2 and P.k2 * P.D < P.slots and P.D == 2 * P.d and 1 <= P.wG and 1 <= P.wP
            and 1 <= P.w0 <= P.W)


def shareOk(P, S):
    return 1 <= S.mult and len(S.negs) == len(S.negm) and all(len(Ru.gram) <= P.d + 1 for Ru in S.roots)


def flags(P, T):
    return (paramsOk(P) and boxOk(P, T.bu) and boxOk(P, T.bv) and boxOk(P, T.bt) and shareOk(P, T.s1) and shareOk(P, T.s2)
            and shareOk(P, T.s3) and len(T.r1.gram) <= P.d + 1 and len(T.r2.gram) <= P.d + 1 and len(T.r3.gram) <= P.d + 1
            and all(weightOk(P, w) for w in T.weights))


# ----- the checker ------------------------------------------------------------------------------

def residual(P, T):
    """The number of `Rhat` modulo `2^M` (not reduced)."""
    M = P.W * P.slots
    pM = 1 << M
    mM = pM - 1
    sX, sY, sZ = P.W, P.W * P.k1, P.W * P.k2
    u, v, t = aff(pM, mM, T.bu, 1 << sX), aff(pM, mM, T.bv, 1 << sY), aff(pM, mM, T.bt, 1 << sZ)
    pu, pv, pt = pows(mM, u, P.D + 1, 1), pows(mM, v, P.D + 1, 1), pows(mM, t, P.D + 1, 1)
    fd = fact(P.d)
    m1, m2, m3 = T.s1.mult, T.s2.mult, T.s3.mult
    sh = ((m2 * m3) * shareVal(P, pM, mM, fd, T.s1, u, pu) + (m1 * m3) * shareVal(P, pM, mM, fd, T.s2, v, pv)
          + (m1 * m2) * shareVal(P, pM, mM, fd, T.s3, t, pt))
    ro = (rootedVal(P, pM, mM, T.r1, u, v, t, pu, pv) + rootedVal(P, pM, mM, T.r2, u, t, v, pu, pt)
          + rootedVal(P, pM, mM, T.r3, v, t, u, pv, pt))
    monos = monoGo(sX, sY, sZ, P.d + 1, 1, 1, 1)
    we = weightsGo(P, pM, mM, u, v, t, monos, T.weights, 0)
    return subM(pM, mM, sh + T.c2n, (((2 * m1 * m2 * m3) * (ro & mM)) << P.aF) + T.c2p + we)


def check_ty(P, T):
    M = P.W * P.slots
    pM = 1 << M
    mM = pM - 1
    sp, sn = chebSum(P, T.Np), chebSum(P, T.Nn)
    if not flags(P, T):
        return False
    if not bound(P, T, sp, sn) < (1 << (P.W - 1)):
        return False
    lhs = (residual(P, T) << P.D) & mM
    rhs = subM(pM, mM, chebVal(P, pM, mM, T.Np), chebVal(P, pM, mM, T.Nn)) & mM
    return lhs == rhs and sp + sn <= 2 * (T.Np & mask(P.wN))


# ----- the Gram matrices of the rooted blocks ----------------------------------------------------

def ones(w, n):
    return ((1 << (w * n)) - 1) // mask(w) if w else 0


def vecGo(rb, mr, z, zN, mMg, pMg, bA, bB, n, c, A, Bv, sa, sb):
    """The product `(A - bA) (Bv - bB)` modulo `2^Mg`, where `A`, `Bv` hold the `n` entries of the
    column `c` at the strides `z` and `zN`."""
    for _ in range(n):
        dig = c & mr
        A, Bv = A + (dig << sa), Bv + (dig << sb)
        c, sa, sb = c >> rb, sa + z, sb + zN
    return mulM(mMg, subM(pMg, mMg, A, bA), subM(pMg, mMg, Bv, bB))


def gramGo(rb, mr, z, zN, mMg, pMg, bA, bB, N, cols, S):
    for c in cols:
        S = S + vecGo(rb, mr, z, zN, mMg, pMg, bA, bB, N, c, 0, 0, 0, 0)
    return S


def gramOk(P, n, cols, G):
    """`G` holds the matrix `sum_columns y y^T` for the columns `y` with `N = q (n + 1)` entries."""
    N = P.q * (n + 1)
    z, zN = P.wG, P.wG * N
    pMg = 1 << (zN * N)
    mMg = pMg - 1
    bA, bB = ones(z, N) << (P.rb - 1), ones(zN, N) << (P.rb - 1)
    lhs = gramGo(P.rb, mask(P.rb), z, zN, mMg, pMg, bA, bB, N, cols, 0) & mMg
    rhs = subM(pMg, mMg, G, ones(z, N * N) << (z - 1)) & mMg
    return (1 <= P.rb and 1 <= z and G < pMg and (len(cols) << (2 * P.rb - 2)) < (1 << (z - 1)) and lhs == rhs)


# ----- helpers that are not part of the checker --------------------------------------------------

def spread_dot(W, w0, slots_of, n):
    """A function `col`-builder for tests: digit `j` of the column goes to the slot `slots_of[j]`."""
    def spread(c):
        x = 0
        for j in range(n):
            x += ((c >> (w0 * j)) & mask(w0)) << (W * slots_of[j])
        return x
    return spread


# ----- the data of a certificate (reference of `CAP/Wsos/Cert.lean`) ---------------------------------

def mult(C, a, b, x):
    return max(max(C.n(x) - (1 if x == a else 0), 0) - (1 if x == b else 0), 0)


def tab(f, n):
    return [f(i) for i in range(n)]


def shareOf(C, a, b, c):
    if c == C.last(a, b):
        return Share(mult(C, a, b, c), C.H(a, b), tab(lambda x: C.p(a, b, x), c), tab(lambda x: mult(C, a, b, x), c),
                     [RootUse(C.gram(a), a, b), RootUse(C.gram(b), b, a)])
    return Share(1, C.p(a, b, c))


def tyOf(C, X):
    return Ty(C.box(X.a, X.b), C.box(X.a, X.c), C.box(X.b, X.c), shareOf(C, X.a, X.b, X.c), shareOf(C, X.a, X.c, X.b),
              shareOf(C, X.b, X.c, X.a), Rooted(C.gram(X.a), X.b, X.c), Rooted(C.gram(X.b), X.a, X.c),
              Rooted(C.gram(X.c), X.a, X.b), X.weights, X.c2p, X.c2n, X.Np, X.Nn)


def isKey(a, b, c, X):
    return X.a == a and X.b == b and X.c == c


def findX(a, b, c, xs):
    for X in xs:
        if isKey(a, b, c, X):
            return X
    return TyX(0, 0, 0, [], 0, 0, 0, 0)


def hasX(a, b, c, xs):
    return any(isKey(a, b, c, X) for X in xs)


def nthB(l, i):
    return l[i] if i < len(l) else Box(0, 0, 0)


def nthL(l, i):
    return l[i] if i < len(l) else []


def certOfLists(q, n, box, H, p, gram, last):
    return Cert(lambda x: nth(n, x), lambda a, b: nthB(box, a * q + b), lambda a, b: nth(H, a * q + b),
                lambda a, b, c: nth(p, (a * q + b) * q + c), lambda a: nthL(gram, a), lambda a, b: nth(last, a * q + b))


def certHoldsFlags(P, C, xs):
    """The decidable hypotheses of `CAP.Wsos.CertHolds`: the degree, the number of Gram matrices, the class of
    the share equation of every pair type, and an entry of the list for every triple type that occurs."""
    q = P.q
    if not (P.d <= 8 and all(len(C.gram(a)) == P.d + 1 for a in range(q))):
        return False
    for a in range(q):
        for b in range(a, q):
            l = C.last(a, b)
            if not (l < q and mult(C, a, b, l) > 0 and all(mult(C, a, b, x) == 0 for x in range(l + 1, q))):
                return False
            for c in range(b, q):
                if mult(C, b, c, a) > 0 and mult(C, a, c, b) > 0 and mult(C, a, b, c) > 0 and not hasX(a, b, c, xs):
                    return False
    return True


# ----- a certificate as a whole (reference of `CAP/Wsos/CertKernel.lean`) -----------------------------
#
# Three checks turn the typed bound into a bound for the energy on the domain of the source: the bound
# as a number (`boundOk`), the domain (`domOk`) and the sign conditions (`signOk`, `signsOk`).

def min2(a, b):
    return a if a <= b else b


def max2(a, b):
    return b if a <= b else a


def lo3(a, b, c):
    return min2(a, min2(b, c))


def hi3(a, b, c):
    return max2(a, max2(b, c))


def mid3(a, b, c):
    return max(max(a + b + c - lo3(a, b, c), 0) - hi3(a, b, c), 0)


def typeOf(xs, a, b, c):
    return findX(lo3(a, b, c), mid3(a, b, c), hi3(a, b, c), xs)


def pcnt(C, a, b):
    return C.n(a) * max(C.n(b) - (1 if b == a else 0), 0)


def cnt(C, a, b, c):
    return pcnt(C, a, b) * mult(C, a, b, c)


def smult(C, a, b, c):
    return mult(C, a, b, c) if c == C.last(a, b) else 1


def tmult(C, X):
    return smult(C, X.a, X.b, X.c) * smult(C, X.a, X.c, X.b) * smult(C, X.b, X.c, X.a)


def sumN(f, n):
    return sum(f(x) for x in range(n))


def allN(f, n):
    return all(f(x) for x in range(n))


def sum3N(f, q):
    return sumN(lambda a: sumN(lambda b: sumN(lambda c: f(a, b, c), q), q), q)


def all2N(f, q):
    return allN(lambda a: allN(lambda b: f(a, b), q), q)


def all3N(f, q):
    return allN(lambda a: allN(lambda b: allN(lambda c: f(a, b, c), q), q), q)


def cTerm(C, xs, M, sel, a, b, c):
    X = typeOf(xs, a, b, c)
    mu = tmult(C, X)
    return cnt(C, a, b, c) * sel(X) * (M // mu if mu else 0)


def divOk(C, xs, M, a, b, c):
    mu = tmult(C, typeOf(xs, a, b, c))
    return cnt(C, a, b, c) == 0 or (M % mu if mu else M) == 0


def rootDiag(P, C, a):
    """The sum of the slots of the block `(a, a)` of the Gram matrix of degree 0 of the class `a`."""
    N = P.q * (P.d + 1)
    return linGo(P.wG, mask(P.wG), P.d + 1, P.wG * N, [1] * (P.d + 1),
                 hd(C.gram(a)) >> (P.wG * (a * (P.d + 1) + N * (a * (P.d + 1)))), 0)


def rootNeg(P):
    return ((P.d + 1) * (P.d + 1)) << (P.wG - 1 if P.wG else 0)


def bF(P, M):
    return 6 * fact(P.d) * M


def bR(P, M):
    return bF(P, M) << (P.aF + 2 * P.m * P.d)


def boundSides(P, C, xs, sP, M, tp, tq):
    """The two sides of the comparison of `boundOk`."""
    left = (bF(P, M) << (P.m * P.D + P.aP + sP)) * tp + tq * (
        sum3N(lambda a, b, c: cTerm(C, xs, M, lambda X: X.c2n, a, b, c), P.q)
        + bR(P, M) * sumN(lambda a: C.n(a) * rootDiag(P, C, a), P.q))
    right = tq * (sum3N(lambda a, b, c: cTerm(C, xs, M, lambda X: X.c2p, a, b, c), P.q)
                  + bR(P, M) * sumN(lambda a: C.n(a) * rootNeg(P), P.q))
    return left, right


def boundOk(P, C, xs, sP, M, tp, tq):
    """The bound of the certificate exceeds `tp / tq`."""
    if not (1 <= M and 1 <= tq and all3N(lambda a, b, c: divOk(C, xs, M, a, b, c), P.q)):
        return False
    left, right = boundSides(P, C, xs, sP, M, tp, tq)
    return left < right


def boundValue(P, C, xs, sP, M):
    """The bound of the certificate as a fraction (not part of the checker)."""
    from fractions import Fraction
    left, right = boundSides(P, C, xs, sP, M, 0, 1)
    return Fraction(right - left, bF(P, M) << (P.m * P.D + P.aP + sP))


@dataclass
class Ival:
    """The interval `[(lp - ln) / ld, (hp - hn) / hd]`."""
    lp: int
    ln: int
    ld: int
    hp: int
    hn: int
    hd: int


@dataclass
class Cuts:
    a: int
    b: int
    c: int
    gens: List[Gen]


@dataclass
class Dom:
    iv: Callable[[int, int], Ival]
    cuts: List[Cuts]


def loGen(I, e1, e2, e3):
    return Gen(1, [Term(I.ln, I.lp, 0, 0, 0), Term(I.ld, 0, e1, e2, e3)])


def hiGen(I, e1, e2, e3):
    return Gen(1, [Term(I.hp, I.hn, 0, 0, 0), Term(0, I.hd, e1, e2, e3)])


detGen = Gen(3, [Term(1, 0, 0, 0, 0), Term(0, 1, 0, 0, 2), Term(0, 1, 0, 2, 0), Term(2, 0, 1, 1, 1), Term(0, 1, 2, 0, 0)])
csGenU = Gen(2, [Term(2, 0, 0, 0, 0), Term(0, 1, 0, 0, 2), Term(0, 2, 0, 1, 1), Term(0, 1, 0, 2, 0), Term(2, 0, 1, 0, 0)])
csGenV = Gen(2, [Term(2, 0, 0, 0, 0), Term(0, 1, 0, 0, 2), Term(2, 0, 0, 1, 0), Term(0, 2, 1, 0, 1), Term(0, 1, 2, 0, 0)])
csGenT = Gen(2, [Term(2, 0, 0, 0, 0), Term(2, 0, 0, 0, 1), Term(0, 1, 0, 2, 0), Term(0, 2, 1, 1, 0), Term(0, 1, 2, 0, 0)])
csGenUm = Gen(2, [Term(2, 0, 0, 0, 0), Term(0, 1, 0, 0, 2), Term(2, 0, 0, 1, 1), Term(0, 1, 0, 2, 0), Term(0, 2, 1, 0, 0)])
csGenVm = Gen(2, [Term(2, 0, 0, 0, 0), Term(0, 1, 0, 0, 2), Term(0, 2, 0, 1, 0), Term(2, 0, 1, 0, 1), Term(0, 1, 2, 0, 0)])
csGenTm = Gen(2, [Term(2, 0, 0, 0, 0), Term(0, 2, 0, 0, 1), Term(0, 1, 0, 2, 0), Term(2, 0, 1, 1, 0), Term(0, 1, 2, 0, 0)])


def termBeq(s, t):
    return s.cp == t.cp and s.cn == t.cn and s.e1 == t.e1 and s.e2 == t.e2 and s.e3 == t.e3


def termsBeq(l, l2):
    return len(l) == len(l2) and all(termBeq(s, t) for s, t in zip(l, l2))


def genBeq(g, k):
    return g.deg == k.deg and termsBeq(g.terms, k.terms)


def genMem(g, l):
    return any(genBeq(g, k) for k in l)


def gensIn(allowed, l):
    return all(genMem(g, allowed) for g in l)


def weightsIn(allowed, weights):
    return all(gensIn(allowed, w.gens) for w in weights)


def findCuts(a, b, c, l):
    for X in l:
        if X.a == a and X.b == b and X.c == c:
            return X.gens
    return []


def domGens(Dm, a, b, c):
    return [loGen(Dm.iv(a, b), 1, 0, 0), hiGen(Dm.iv(a, b), 1, 0, 0), loGen(Dm.iv(a, c), 0, 1, 0), hiGen(Dm.iv(a, c), 0, 1, 0),
            loGen(Dm.iv(b, c), 0, 0, 1), hiGen(Dm.iv(b, c), 0, 0, 1), detGen, csGenU, csGenV, csGenT,
            csGenUm, csGenVm, csGenTm] + findCuts(a, b, c, Dm.cuts)


def boxIn(P, b, I):
    return (1 <= I.ld and 1 <= I.hd
            and b.cp * I.ld + (I.ln << P.m) <= (I.lp << P.m) + (b.cn + b.rho) * I.ld
            and (I.hp << P.m) + b.cn * I.hd <= (I.hn << P.m) + (b.cp + b.rho) * I.hd)


def cutsOk(cuts):
    return all(genOk(g) for X in cuts for g in X.gens)


def domOk(P, C, Dm, xs):
    return (all2N(lambda a, b: b < a or pcnt(C, a, b) == 0 or boxIn(P, C.box(a, b), Dm.iv(a, b)), P.q)
            and all(weightsIn(domGens(Dm, X.a, X.b, X.c), X.weights) for X in xs) and cutsOk(Dm.cuts))


@dataclass
class Sign:
    """The witness of a sign condition: an instance of `certgen/unipos_poly.py` and the factor `den`."""
    pp: object
    Pp: int
    c0: int
    cuts: List[int]
    den: int


def hDig(P, H, j):
    return (H >> (P.wP * j)) & mask(P.wP) if j <= P.D else 1 << (P.wP - 1 if P.wP else 0)


def linkAt(P, sP, H, S, j):
    pw = S.den ** max(P.D + 1 - j, 0)
    b0 = 1 << (S.pp.aH - 1 if S.pp.aH else 0)
    prev = (1 << (P.wP - 1 if P.wP else 0)) if j == 0 else hDig(P, H, j - 1)
    top = ((S.den ** (P.D + 1)) << sP) if j == 0 else 0
    return ((S.Pp >> (S.pp.W * j)) & mask(S.pp.W)) + 2 * pw * hDig(P, H, j) == b0 + 2 * pw * prev + top


def lastK(cuts, prev):
    return cuts[-1] if cuts else prev


def signOk(P, sP, H, I, S):
    from . import unipos_poly as U
    sc = S.den << S.pp.s
    return (U.check(S.pp, S.Pp, S.c0, S.cuts) and S.pp.n == P.D + 1 and allN(lambda j: linkAt(P, sP, H, S, j), P.D + 2)
            and 1 <= S.den and 1 <= I.ld and 1 <= I.hd
            and I.ld * S.c0 + sc * I.ln <= I.ld * S.pp.off + sc * I.lp
            and sc * I.hp + I.hd * S.pp.off <= I.hd * lastK(S.cuts, S.c0) + sc * I.hn)


def signsOk(P, C, Dm, sP, sg):
    return all2N(lambda a, b: b < a or pcnt(C, a, b) == 0 or signOk(P, sP, C.H(a, b), Dm.iv(a, b), sg(a, b)), P.q)


# ---- the claims: the conditions (D1) and (D2) of the source (`CAP.Wsos.claimOk`)

@dataclass
class CapW:
    """The witness of the lower end of an interval of the domain: `kind = 0` for the lower end of the claim,
    `1` (`2`) for the cap bound through the partner of the point of the first (second) class in the one-edge
    type `(w1, w2)`, with the witness `lp / lq`."""
    kind: int
    w1: int
    w2: int
    lp: int
    lq: int


@dataclass
class SupW:
    """The witness of a support cut `kap * (the two inner products of the root) + B * (the third) + G`: the
    number `root` of the root in the triple, its one-edge type `(w1, w2)` and the witness `ap / aq`."""
    root: int
    w1: int
    w2: int
    kap: int
    B: int
    G: int
    ap: int
    aq: int


@dataclass
class Claim:
    K: Callable[[int, int], Ival]
    cap: Callable[[int, int], CapW]
    sup: List[SupW]
    tp: int
    tq: int


def oneEdge(q, C, w1, w2):
    return w2 < q and ((w1 == w2 and C.n(w1) == 2) or (w1 < w2 and C.n(w1) == 1 and C.n(w2) == 1))


def partnerOf(w1, w2, a):
    return w2 if a == w1 else w1


def inEdge(w1, w2, a):
    return a == w1 or a == w2


def hiLe(I, tp, tq):
    return I.hp * tq <= I.hn * tq + tp * I.hd


def hiLeHi(K, J):
    return K.hp * J.hd + J.hn * K.hd <= J.hp * K.hd + K.hn * J.hd


def loLeLo(J, K):
    return J.lp * K.ld + K.ln * J.ld <= K.lp * J.ld + J.ln * K.ld


def capIneq(J, Kw, lp, lq, tp, tq):
    """With `a = lp / lq`, `T = tp / tq`, `c = -(hi Kw)`, `m = -(lo J) - a T`: `m >= 0` and `1 + a^2 - 2 a c <= m^2`."""
    if not J.lp * lq * tq + lp * tp * J.ld <= J.ln * lq * tq:
        return False
    Mn = J.ln * lq * tq - (J.lp * lq * tq + lp * tp * J.ld)
    sc = J.ld * J.ld * (tq * tq)
    return (lq * lq * Kw.hd + lp * lp * Kw.hd + 2 * (lp * lq) * Kw.hp) * sc <= Mn * Mn * Kw.hd + 2 * (lp * lq) * Kw.hn * sc


def capLow(q, C, Cl, J, K, w, a, b):
    if w.kind == 0:
        return loLeLo(J, K)
    side = (inEdge(w.w1, w.w2, a) and partnerOf(w.w1, w.w2, a) != b) if w.kind == 1 else \
        (inEdge(w.w1, w.w2, b) and partnerOf(w.w1, w.w2, b) != a)
    return (1 <= w.lq and oneEdge(q, C, w.w1, w.w2) and 1 <= Cl.K(w.w1, w.w2).hd and side
            and capIneq(J, Cl.K(w.w1, w.w2), w.lp, w.lq, Cl.tp, Cl.tq))


def capOk(q, C, Dm, Cl, a, b):
    J, K = Dm.iv(a, b), Cl.K(a, b)
    return (1 <= K.ld and 1 <= K.hd and 1 <= J.ld and 1 <= J.hd and hiLe(K, Cl.tp, Cl.tq) and hiLeHi(K, J)
            and capLow(q, C, Cl, J, K, Cl.cap(a, b), a, b))


def supGen(w):
    if w.root == 0:
        return Gen(1, [Term(w.G, 0, 0, 0, 0), Term(w.B, 0, 0, 0, 1), Term(w.kap, 0, 0, 1, 0), Term(w.kap, 0, 1, 0, 0)])
    if w.root == 1:
        return Gen(1, [Term(w.G, 0, 0, 0, 0), Term(w.kap, 0, 0, 0, 1), Term(w.B, 0, 0, 1, 0), Term(w.kap, 0, 1, 0, 0)])
    return Gen(1, [Term(w.G, 0, 0, 0, 0), Term(w.kap, 0, 0, 0, 1), Term(w.kap, 0, 0, 1, 0), Term(w.B, 0, 1, 0, 0)])


def supIneq(Kw, w, tp, tq):
    """With `beta = B / kap`, `gamma = G / kap`, `alpha = ap / aq`, `T = tp / tq`, `c = -(hi Kw)`:
    `2 beta gamma >= 2 beta^2 + 4 alpha beta T + 1 + alpha^2 - 2 alpha c`."""
    return (2 * (w.B * w.B) * (w.aq * w.aq) * tq * Kw.hd + w.kap * w.kap * (w.aq * w.aq + w.ap * w.ap) * tq * Kw.hd
            + 4 * w.ap * w.aq * w.B * tp * w.kap * Kw.hd + 2 * (w.kap * w.kap) * (w.ap * w.aq) * Kw.hp * tq
            <= 2 * (w.B * w.G) * (w.aq * w.aq) * tq * Kw.hd + 2 * (w.kap * w.kap) * (w.ap * w.aq) * Kw.hn * tq)


def rootCls(a, b, c, r):
    return a if r == 0 else b if r == 1 else c


def restCls1(a, b, c, r):
    return b if r == 0 else a


def restCls2(a, b, c, r):
    return c if r <= 1 else b


def supOk(q, C, Cl, a, b, c, g, w):
    rc = rootCls(a, b, c, w.root)
    return (genBeq(g, supGen(w)) and w.root <= 2 and 1 <= w.kap and 1 <= w.B and 1 <= w.aq
            and oneEdge(q, C, w.w1, w.w2) and inEdge(w.w1, w.w2, rc)
            and partnerOf(w.w1, w.w2, rc) != restCls1(a, b, c, w.root)
            and partnerOf(w.w1, w.w2, rc) != restCls2(a, b, c, w.root)
            and 1 <= Cl.K(w.w1, w.w2).hd and supIneq(Cl.K(w.w1, w.w2), w, Cl.tp, Cl.tq))


def claimOk(P, C, Dm, Cl):
    """The domain contains the claim: (D1) for every pair type that occurs, (D2) for every cut."""
    return (1 <= Cl.tq and Cl.tp < Cl.tq
            and all2N(lambda a, b: b < a or pcnt(C, a, b) == 0 or capOk(P.q, C, Dm, Cl, a, b), P.q)
            and all(any(supOk(P.q, C, Cl, X.a, X.b, X.c, g, w) for w in Cl.sup) for X in Dm.cuts for g in X.gens))


def nthC(l, i):
    return l[i] if i < len(l) else CapW(0, 0, 0, 0, 0)


def claimOfLists(q, K, cap, sup, tp, tq):
    return Claim(lambda a, b: nthI(K, a * q + b), lambda a, b: nthC(cap, a * q + b), sup, tp, tq)


def nthI(l, i):
    return l[i] if i < len(l) else Ival(0, 0, 0, 0, 0, 0)


def domOfLists(q, iv, cuts):
    return Dom(lambda a, b: nthI(iv, a * q + b), cuts)


def signOf(q, l, a, b):
    from . import unipos_poly as U
    i = a * q + b
    return l[i] if i < len(l) else Sign(U.Params(0, 0, 0, 0, 0, 0, 0), 0, 0, [], 0)
