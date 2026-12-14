#!/usr/bin/env python3
"""Exact checker for certificates of the typed three-point bound with two-point terms (format "N16-typed-cert-1").

    python3 check16.py CERT.json[.gz] [--upper P/Q] [--target P/Q] [--cfg CFG.json] [--report OUT.json]
                                      [--pure] [--types]

The program reads a certificate, computes from it, in exact rational arithmetic, a number B and prints it.  The statement
that this computation proves (STATEMENT.md, Theorem 1): every configuration of the cell that the certificate names satisfies

        sum_{pairs} ( f(t_xy) + extra_ab(t_xy) )  >=  B,          f(t) = (2 - 2t)^(-1/2).

A certificate cannot be "wrong": whatever numbers it holds, the B that is computed from them is a valid bound (it may be
useless).  What the program refuses are files that are not of the format.

  --upper P/Q    also print  P/Q - B  (the offset of a penalized cell against an upper bound for the least energy)
  --target P/Q   exit status 0 only if B > P/Q
  --cfg FILE     compare the cell of the certificate with a configuration file of N16/cfg (class sizes and intervals must be
                 equal as rational numbers; the added polynomials are compared as numbers and the largest difference is printed)
  --report FILE  write the results as JSON (with the checksum of the certificate and of this program)
  --pure         use Python's fractions even if gmpy2 is installed
  --types        print one line for every triple type and pair type

Only the standard library is used; gmpy2 (if present, and unless --pure) replaces fractions.Fraction by its rationals, which
changes the running time and nothing else.  The program must not be run with python -O (it does not rely on assert, but it
refuses anyway, so that nobody has to check that).
"""
import gzip
import hashlib
import itertools
import json
import operator
import sys
import time
from fractions import Fraction
from math import comb

FORMAT = "N16-typed-cert-1"
WEIGHTS = ("one", "lo0", "hi0", "lo1", "hi1", "lo2", "hi2", "det")


class Reject(Exception):
    """The file is not a certificate of the format."""


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------------------------------------------------------------------------------------- rational numbers
Q = Fraction
BACKEND = "fractions.Fraction"


def use_gmpy2():
    global Q, BACKEND
    try:
        import gmpy2
    except ImportError:
        return
    Q = gmpy2.mpq
    BACKEND = "gmpy2.mpq " + gmpy2.version()
    TAB.TM, TAB.MC = cheb_table(1), mono_table(1)       # the tables are rebuilt with the new numbers


def as_fraction(x):
    return Fraction(int(x.numerator), int(x.denominator))


def rat(s, what):
    """A rational number from a string "p/q" or "p" or from an integer of the file."""
    if isinstance(s, bool):
        raise Reject(f"{what}: not a number")
    if isinstance(s, int):
        return Q(s)
    need(isinstance(s, str), f"{what}: not a rational number")
    parts = s.split("/")
    need(len(parts) in (1, 2), f"{what}: not a rational number")
    try:
        p = int(parts[0])
        q = int(parts[1]) if len(parts) == 2 else 1
    except ValueError:
        raise Reject(f"{what}: not a rational number")
    need(q > 0, f"{what}: denominator not positive")
    return Q(p, q)


def isint(x):
    return isinstance(x, int) and not isinstance(x, bool)


def intmat(obj, what, rows=None):
    """A matrix of dyadic numbers {"e": E, "m": [[integers]]}: returns (integer rows, E).  The value of an entry is m / 2^E."""
    need(isinstance(obj, dict) and set(obj) == {"e", "m"}, f"{what}: not a dyadic matrix")
    e, m = obj["e"], obj["m"]
    need(isint(e) and 0 <= e <= 4096, f"{what}: bad exponent")
    need(isinstance(m, list), f"{what}: rows missing")
    if rows is not None:
        need(len(m) == rows, f"{what}: {len(m)} rows, expected {rows}")
    width = None
    for r in m:
        need(isinstance(r, list) and all(isint(x) for x in r), f"{what}: a row is not a list of integers")
        if width is None:
            width = len(r)
        need(len(r) == width, f"{what}: rows of different lengths")
    return m, e


# ---------------------------------------------------------------------------------------------- polynomials
def cheb_table(n):
    """T_0, ..., T_n as lists of integer coefficients in the monomials."""
    T = [[1], [0, 1]]
    for j in range(2, n + 1):
        a = [0] + [2 * c for c in T[j - 1]]
        b = T[j - 2] + [0] * (len(a) - len(T[j - 2]))
        T.append([x - y for x, y in zip(a, b)])
    return T[:n + 1]


def mono_table(n):
    """x^p = sum_m MC[p][m] T_m(x), p = 0..n: list of dictionaries {m: rational}."""
    out = []
    for p in range(n + 1):
        row = {}
        for m in range(p % 2, p + 1, 2):
            c = Q(comb(p, (p - m) // 2), 2 ** (p - 1)) if p >= 1 else Q(1)
            if m == 0 and p >= 1:
                c = c / 2
            row[m] = c
        out.append(row)
    return out


class Tables:
    """Chebyshev polynomials in monomials and back, grown on demand and tested against each other."""

    def __init__(self):
        self.TM, self.MC = cheb_table(1), mono_table(1)

    def grow(self, n):
        if n < len(self.TM):
            return
        self.TM, self.MC = cheb_table(n), mono_table(n)
        for p in range(n + 1):                          # sum_m MC[p][m] T_m must be x^p
            acc = [Q(0)] * (p + 1)
            for m, c in self.MC[p].items():
                for i, t in enumerate(self.TM[m]):
                    acc[i] += c * t
            if acc != [Q(0)] * p + [Q(1)]:
                raise RuntimeError("internal error: the Chebyshev tables are inconsistent")

    def T(self, j):
        self.grow(j)
        return self.TM[j]

    def M(self, p):
        self.grow(p)
        return self.MC[p]


TAB = Tables()


def uadd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def umul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def ucompose(p, q):
    """p(q(x)) for polynomials given by their coefficient lists (Horner)."""
    out = []
    for c in reversed(p):
        out = umul(out, q)
        if out:
            out[0] += c
        else:
            out = [c]
    return out


def ucheb_to_mono(c):
    """sum_j c[j] T_j as a list of coefficients in the monomials."""
    out = [Q(0)] * len(c)
    for j, cj in enumerate(c):
        if cj:
            for i, t in enumerate(TAB.T(j)):
                if t:
                    out[i] += cj * t
    return out


def umono_to_cheb(p):
    out = [Q(0)] * len(p)
    for i, c in enumerate(p):
        if c:
            for m, w in TAB.M(i).items():
                out[m] += c * w
    return out


def padd(p, q, s=1):
    """p + s q for polynomials in three variables, dictionaries {(i, j, k): coefficient}; p is changed and returned."""
    for e, c in q.items():
        v = p.get(e, 0) + s * c
        if v:
            p[e] = v
        elif e in p:
            del p[e]
    return p


def pmul(p, q):
    out = {}
    for (a0, a1, a2), c1 in p.items():
        for (b0, b1, b2), c2 in q.items():
            e = (a0 + b0, a1 + b1, a2 + b2)
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c}


def pscale(p, s):
    return {e: c * s for e, c in p.items()}


def axis_poly(coefs, axis):
    """A polynomial in one of the three variables from its list of coefficients."""
    out = {}
    for i, c in enumerate(coefs):
        if c:
            e = [0, 0, 0]
            e[axis] = i
            out[tuple(e)] = c
    return out


def pmono_to_cheb(p):
    """The coefficients of a polynomial in three variables in the basis T_i(x) T_j(y) T_k(z)."""
    out = {}
    for (i, j, k), c in p.items():
        for mi, wi in TAB.M(i).items():
            ci = c * wi
            for mj, wj in TAB.M(j).items():
                cij = ci * wj
                for mk, wk in TAB.M(k).items():
                    e = (mi, mj, mk)
                    out[e] = out.get(e, 0) + cij * wk
    return out


def mexps(deg):
    """Exponents (i, j, k) with i + j + k <= deg, ordered by total degree and then lexicographically."""
    return sorted((e for e in itertools.product(range(deg + 1), repeat=3) if sum(e) <= deg), key=lambda e: (sum(e), e))


def gram(Y):
    """Y Y^T for a list of integer rows."""
    n = len(Y)
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        yi = Y[i]
        for j in range(i + 1):
            G[i][j] = G[j][i] = sum(map(operator.mul, yi, Y[j]))
    return G


# ---------------------------------------------------------------------------------------------- the certificate
class Cert:
    def __init__(self, obj):
        need(isinstance(obj, dict), "the file is not a JSON object")
        need(obj.get("format") == FORMAT, f"format is not {FORMAT}")
        allowed = {"format", "name", "comment", "N", "class_sizes", "pairs", "roots", "zonal", "triples", "provenance"}
        need(set(obj) <= allowed, f"unknown keys: {sorted(set(obj) - allowed)}")
        self.name = obj.get("name")
        sizes = obj.get("class_sizes")
        need(isinstance(sizes, list) and sizes and all(isint(n) and n >= 1 for n in sizes), "class_sizes: positive integers expected")
        self.sizes = sizes
        self.C = C = len(sizes)
        self.N = sum(sizes)
        need(obj.get("N") == self.N, "N is not the sum of the class sizes")
        need(self.N >= 3, "fewer than three points")
        self.edges = [(a, b) for a in range(C) for b in range(a, C) if a != b or sizes[a] >= 2]
        self.triples = [t for t in itertools.combinations_with_replacement(range(C), 3)
                        if all(t.count(i) <= sizes[i] for i in set(t))]
        self._pairs(obj.get("pairs"))
        self._roots(obj.get("roots", []))
        self._zonal(obj.get("zonal", []))
        self._triples(obj.get("triples", []))

    # multiplicities
    def mult(self, a, b, c):
        """Number of points of class c other than one point of class a and another of class b."""
        return self.sizes[c] - (c == a) - (c == b)

    def npairs(self, a, b):
        return comb(self.sizes[a], 2) if a == b else self.sizes[a] * self.sizes[b]

    def ntriples(self, t):
        out = 1
        for c in set(t):
            out *= comb(self.sizes[c], t.count(c))
        return out

    def edge(self, a, b):
        return (a, b) if a <= b else (b, a)

    # ---- pair types
    def _pairs(self, lst):
        need(isinstance(lst, list), "pairs: a list is expected")
        self.pair = {}
        for rec in lst:
            need(isinstance(rec, dict), "pairs: an entry is not an object")
            need(set(rec) <= {"a", "b", "lo", "hi", "extra", "s0", "s1", "shares", "minor"}, f"pairs: unknown keys {sorted(rec)}")
            a, b = rec.get("a"), rec.get("b")
            need(isint(a) and isint(b) and (a, b) in self.edges, f"pairs: ({a}, {b}) is not a pair type of the classes")
            need((a, b) not in self.pair, f"pairs: ({a}, {b}) occurs twice")
            w = f"pair ({a}, {b})"
            lo, hi = rat(rec.get("lo"), w + " lo"), rat(rec.get("hi"), w + " hi")
            need(lo < hi < 1, w + ": the interval must satisfy lo < hi < 1")
            need(isinstance(rec.get("extra", []), list), w + ": extra is not a list")
            extra = [rat(x, w + " extra") for x in rec.get("extra", [])]
            s0, s1 = rat(rec.get("s0"), w + " s0"), rat(rec.get("s1"), w + " s1")
            # [s0, s1] must contain sqrt(2 - 2t) for all t of the interval
            need(0 < s0 < s1 and s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo, w + ": [s0, s1] does not contain sqrt(2 - 2t), t in [lo, hi]")
            shares = {}
            sh = rec.get("shares", {})
            need(isinstance(sh, dict), w + ": shares is not an object")
            for key, val in sh.items():
                need(isinstance(key, str) and key.isdigit() and int(key) < self.C and str(int(key)) == key, w + f": bad class {key!r} of a share")
                c = int(key)
                need(self.mult(a, b, c) > 0, w + f": a share for the class {c}, which has no third point")
                need(isinstance(val, dict) and set(val) == {"e", "c"}, w + ": a share is not a dyadic vector")
                (row,), e = intmat({"e": val["e"], "m": [val["c"]]}, w + f" share {c}")
                den = 2 ** e
                shares[c] = ucheb_to_mono([Q(x, den) for x in row])
            minor = {}
            mn = rec.get("minor", {})
            need(isinstance(mn, dict) and set(mn) <= {"lo", "hi"}, w + ": minor must have the keys lo, hi at most")
            for key, val in mn.items():
                minor[key] = intmat(val, w + " minor " + key)
            self.pair[(a, b)] = dict(lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, extra=extra, s0=s0, s1=s1,
                                     shares=shares, minor=minor)
        missing = [e for e in self.edges if e not in self.pair]
        need(not missing, f"pairs: no entry for the pair types {missing[:5]}")

    # ---- rooted blocks
    def _roots(self, lst):
        need(isinstance(lst, list), "roots: a list is expected")
        self.root = {}
        for rec in lst:
            need(isinstance(rec, dict) and set(rec) == {"a", "k", "feats", "Y"}, "roots: an entry has not the keys a, k, feats, Y")
            a, k, feats = rec["a"], rec["k"], rec["feats"]
            need(isint(a) and 0 <= a < self.C and isint(k) and 0 <= k <= 64, "roots: bad class or order")
            need((a, k) not in self.root, f"roots: the block ({a}, {k}) occurs twice")
            w = f"root block ({a}, {k})"
            need(isinstance(feats, list), w + ": feats is not a list")
            fl = []
            for ft in feats:
                if ft == ["g"]:
                    need(k == 0, w + ": the feature g belongs to the order 0 only")
                    fl.append(("g", 0))
                else:
                    need(isinstance(ft, list) and len(ft) == 2 and isint(ft[0]) and isint(ft[1]), w + ": bad feature")
                    b, i = ft
                    need(0 <= b < self.C and self.edge(a, b) in self.pair and 0 <= i <= 64, w + f": bad feature {ft}")
                    fl.append((b, i))
            need(len(set(fl)) == len(fl), w + ": a feature occurs twice")
            Y, e = intmat(rec["Y"], w, rows=len(fl))
            self.root[(a, k)] = dict(feats=fl, F=gram(Y), den=4 ** e)
        self.kmax = max((k for (_, k) in self.root), default=-1)

    def beta(self, a, k, b, c):
        """The bilinear form of the rooted block (a, k) for endpoints of the classes b and c: a table B[p][q] of rationals,
        coefficient of x^p y^q, where x, y are the box coordinates of the pair types (a, b) and (a, c).  None if zero."""
        blk = self.root.get((a, k))
        if blk is None:
            return None
        fb = [(j, i) for j, (cl, i) in enumerate(blk["feats"]) if cl == "g" or cl == b]
        fc = [(j, i) for j, (cl, i) in enumerate(blk["feats"]) if cl == "g" or cl == c]
        if not fb or not fc:
            return None
        F = blk["F"]
        nb, nc = max(i for _, i in fb) + 1, max(i for _, i in fc) + 1
        out = [[0] * nc for _ in range(nb)]
        for j, i in fb:
            Ti = TAB.T(i)
            for j2, i2 in fc:
                f = F[j][j2]
                if f:
                    Ti2 = TAB.T(i2)
                    for p, tp in enumerate(Ti):
                        if tp:
                            row = out[p]
                            ftp = f * tp
                            for q, tq in enumerate(Ti2):
                                if tq:
                                    row[q] += ftp * tq
        den = blk["den"]
        return [[Q(x, den) for x in row] for row in out]

    # ---- two-point terms
    def _zonal(self, lst):
        need(isinstance(lst, list), "zonal: a list is expected")
        self.zon = {}
        for rec in lst:
            need(isinstance(rec, dict) and set(rec) == {"n", "V"}, "zonal: an entry has not the keys n, V")
            n = rec["n"]
            need(isint(n) and 1 <= n <= 512 and n not in self.zon, "zonal: bad or repeated degree")
            V, e = intmat(rec["V"], f"zonal block {n}", rows=self.C)
            self.zon[n] = dict(Cm=gram(V), den=4 ** e)

    # ---- sums of squares of the triple types
    def _triples(self, lst):
        need(isinstance(lst, list), "triples: a list is expected")
        self.sos = {}
        for rec in lst:
            need(isinstance(rec, dict) and set(rec) == {"t", "blocks"}, "triples: an entry has not the keys t, blocks")
            t = rec["t"]
            need(isinstance(t, list) and len(t) == 3 and all(isint(x) for x in t) and tuple(t) in self.triples,
                 f"triples: {t} is not a triple type of the classes")
            t = tuple(t)
            need(t not in self.sos, f"triples: {t} occurs twice")
            need(isinstance(rec["blocks"], list), "triples: blocks is not a list")
            blocks = []
            for bl in rec["blocks"]:
                need(isinstance(bl, dict) and set(bl) == {"w", "deg", "U"}, f"triple {t}: a block has not the keys w, deg, U")
                need(bl["w"] in WEIGHTS, f"triple {t}: unknown weight {bl['w']!r}")
                need(isint(bl["deg"]) and 0 <= bl["deg"] <= 32, f"triple {t}: bad degree")
                U, e = intmat(bl["U"], f"triple {t} block {bl['w']}", rows=comb(bl["deg"] + 3, 3))
                blocks.append((bl["w"], bl["deg"], U, e))
            self.sos[t] = blocks


# ---------------------------------------------------------------------------------------------- the computation
def linear(pr, axis):
    """The inner product of a pair type as a polynomial in the box coordinate that is the variable `axis`."""
    return padd(axis_poly([pr["mid"]], axis), axis_poly([Q(0), pr["rad"]], axis))


def circle_kernels(K, U, V, T):
    """Q_0, ..., Q_K with Q_0 = 1, Q_1 = T - U V, Q_k = 2 Q_1 Q_(k-1) - (1 - U^2)(1 - V^2) Q_(k-2), as polynomials."""
    one = {(0, 0, 0): Q(1)}
    A = padd(dict(T), pmul(U, V), -1)
    W = pmul(padd(dict(one), pmul(U, U), -1), padd(dict(one), pmul(V, V), -1))
    out = [one, A]
    for k in range(2, K + 1):
        out.append(padd(pscale(pmul(A, out[k - 1]), 2), pmul(W, out[k - 2]), -1))
    return out[:K + 1]


_SOS_BASIS = {}


def sos_basis(deg):
    """For the basis T_i(x) T_j(y) T_k(z), i + j + k <= deg: the exponents, and for every basis element its integer
    coefficients in the monomials as a list of (index of the monomial in the same list of exponents, coefficient)."""
    if deg not in _SOS_BASIS:
        E = mexps(deg)
        idx = {e: n for n, e in enumerate(E)}
        rows = []
        for (i, j, k) in E:
            row = []
            for a, ca in enumerate(TAB.T(i)):
                if ca:
                    for b, cb in enumerate(TAB.T(j)):
                        if cb:
                            for c, cc in enumerate(TAB.T(k)):
                                if cc:
                                    row.append((idx[(a, b, c)], ca * cb * cc))
            rows.append(row)
        _SOS_BASIS[deg] = (E, rows)
    return _SOS_BASIS[deg]


def sos_poly(deg, U, e):
    """The polynomial  sum_columns ( sum_p U[p][col] b_p )^2 / 4^e  in the monomials (dictionary of rationals)."""
    E, rows = sos_basis(deg)
    n = len(E)
    r = len(U[0]) if U else 0
    if r == 0:
        return {}
    Um = [[0] * r for _ in range(n)]                    # the factor in the monomial basis
    for p, row in enumerate(rows):
        Up = U[p]
        if any(Up):
            for m, c in row:
                tgt = Um[m]
                for col in range(r):
                    tgt[col] += c * Up[col]
    acc = {}
    for m1 in range(n):
        r1 = Um[m1]
        e1 = E[m1]
        for m2 in range(m1 + 1):
            v = sum(map(operator.mul, r1, Um[m2]))
            if v:
                e2 = E[m2]
                key = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])
                acc[key] = acc.get(key, 0) + (v if m1 == m2 else 2 * v)
    den = 4 ** e
    return {k: Q(v, den) for k, v in acc.items() if v}


def triple_poly(ct, t):
    """P_T: the three shares minus twice the three rooted forms minus the weighted sums of squares, as a polynomial in the
    box coordinates (x, y, z) of the pair types (a, b), (a, c), (b, c) of the triple type T = (a, b, c)."""
    a, b, c = t
    prs = [ct.pair[(a, b)], ct.pair[(a, c)], ct.pair[(b, c)]]
    lin = [linear(prs[q], q) for q in range(3)]
    P = {}
    # shares: p^c_ab(x) + p^b_ac(y) + p^a_bc(z)
    for axis, (pr, third) in enumerate(zip(prs, (c, b, a))):
        sh = pr["shares"].get(third)
        if sh:
            padd(P, axis_poly(sh, axis))
    # rooted forms: (root; class and variable of the first endpoint; of the second endpoint; variable of the third pair)
    if ct.kmax >= 0:
        S = {}
        for root, e1, ax1, e2, ax2, ax3 in ((a, b, 0, c, 1, 2), (b, a, 0, c, 2, 1), (c, a, 1, b, 2, 0)):
            tabs = [ct.beta(root, k, e1, e2) for k in range(ct.kmax + 1)]
            if all(tb is None for tb in tabs):
                continue
            Qk = circle_kernels(ct.kmax, lin[ax1], lin[ax2], lin[ax3])
            for k, tb in enumerate(tabs):
                if tb is None:
                    continue
                bp = {}
                for p, row in enumerate(tb):
                    for q, v in enumerate(row):
                        if v:
                            e = [0, 0, 0]
                            e[ax1] += p
                            e[ax2] += q
                            bp[tuple(e)] = bp.get(tuple(e), 0) + v
                padd(S, pmul(Qk[k], bp))
        padd(P, S, -2)
    # sums of squares with their weights
    one = {(0, 0, 0): Q(1)}
    for (w, deg, U, e) in ct.sos.get(t, []):
        sig = sos_poly(deg, U, e)
        if not sig:
            continue
        if w == "one":
            wp = one
        elif w == "det":
            u, v, tt = lin
            wp = padd(padd(padd(padd(dict(one), pscale(pmul(pmul(u, v), tt), 2)), pmul(u, u), -1), pmul(v, v), -1), pmul(tt, tt), -1)
        else:
            ex = [0, 0, 0]
            ex[int(w[2])] = 1
            wp = {(0, 0, 0): Q(1), tuple(ex): Q(1 if w[:2] == "lo" else -1)}
        padd(P, pmul(wp, sig), -1)
    return P


def lower_bound_box(P):
    """A lower bound of a polynomial on [-1, 1]^3: its constant Chebyshev coefficient minus the sum of the absolute values
    of the others.  Returns (bound, sum of absolute values of the non-constant coefficients)."""
    N = pmono_to_cheb(P)
    c0 = N.get((0, 0, 0), Q(0))
    l1 = sum((abs(v) for e, v in N.items() if e != (0, 0, 0)), Q(0))
    return c0 - l1, l1


def pair_poly(ct, a, b):
    """K_ab in the monomials of the box coordinate x of the pair type (a, b) (list of rationals):
    sum_c m_c p^c_ab + R_ab - extra_ab + 2 sum_n C^(n)_ab P_n."""
    pr = ct.pair[(a, b)]
    t = [pr["mid"], pr["rad"]]                           # the inner product as a polynomial in x
    K = []
    for c, sh in pr["shares"].items():
        K = uadd(K, [ct.mult(a, b, c) * x for x in sh])
    # rooted terms of the ordered pairs (root in a, endpoint in b) and (root in b, endpoint in a)
    w1 = uadd([Q(1)], umul(t, t), -1)                     # 1 - t^2
    for root, other in ((a, b), (b, a)):
        wk = [Q(1)]
        for k in range(ct.kmax + 1):
            tb = ct.beta(root, k, other, other)
            if tb is not None:
                diag = [Q(0)] * (2 * len(tb) - 1)
                for p, row in enumerate(tb):
                    for q, v in enumerate(row):
                        diag[p + q] += v
                K = uadd(K, umul(wk, diag))
            wk = umul(wk, w1)
        blk = ct.root.get((root, 0))
        if blk is not None:                              # 2 rho^T F phi(y): rho is one on the features g
            F, den = blk["F"], blk["den"]
            gs = [j for j, (cl, _) in enumerate(blk["feats"]) if cl == "g"]
            lin = []
            for j, (cl, i) in enumerate(blk["feats"]):
                if cl == "g" or cl == other:
                    f = sum(F[g][j] for g in gs)
                    if f:
                        lin = uadd(lin, [Q(2 * f * x, den) for x in TAB.T(i)])
            K = uadd(K, lin)
    if pr["extra"]:
        K = uadd(K, ucompose(pr["extra"], t), -1)
    if ct.zon:
        L = max(ct.zon)
        Pn = [[Q(1)], list(t)]                           # Legendre polynomials of t = mid + rad x
        for n in range(1, L):
            nxt = uadd([(2 * n + 1) * x for x in umul(t, Pn[n])], [n * x for x in Pn[n - 1]], -1)
            Pn.append([x / (n + 1) for x in nxt])
        for n, z in ct.zon.items():
            cab = z["Cm"][a][b]
            if cab:
                K = uadd(K, [Q(2 * cab, z["den"]) * x for x in Pn[n]])
    return [Q(x) for x in K]


def minorant_loss(ct, a, b, K):
    """eps >= 0 such that K(x(t)) - eps <= (2 - 2t)^(-1/2) for t in [lo, hi], from the identity
        1 - s K = (1 + xi) sigma_lo + (1 - xi) sigma_hi + r,      s = sqrt(2 - 2t) = (s0 + s1)/2 + (s1 - s0)/2 xi,
    with sums of squares sigma and the remainder r >= r_min on [-1, 1]:  eps = max(0, -r_min) / s0."""
    pr = ct.pair[(a, b)]
    s = [(pr["s0"] + pr["s1"]) / 2, (pr["s1"] - pr["s0"]) / 2]
    # x = (2t - lo - hi)/(hi - lo) with t = 1 - s^2/2
    x = [(2 - pr["lo"] - pr["hi"] - c) / (2 * pr["rad"]) if i == 0 else -c / (2 * pr["rad"]) for i, c in enumerate(umul(s, s))]
    r = uadd([Q(1)], umul(s, ucompose(K, x)), -1)
    for key, sign in (("lo", 1), ("hi", -1)):
        if key not in pr["minor"]:
            continue
        V, e = pr["minor"][key]
        rk = len(V[0]) if V else 0
        if not rk:
            continue
        n = len(V)
        Vm = [[0] * rk for _ in range(n)]                # the factor in the monomials of xi
        for j in range(n):
            if any(V[j]):
                for i, tji in enumerate(TAB.T(j)):
                    if tji:
                        tgt = Vm[i]
                        for col in range(rk):
                            tgt[col] += tji * V[j][col]
        sig = [0] * (2 * n - 1)
        for i in range(n):
            for j in range(i + 1):
                v = sum(map(operator.mul, Vm[i], Vm[j]))
                sig[i + j] += v if i == j else 2 * v
        den = 4 ** e
        sig = [Q(v, den) for v in sig]
        r = uadd(r, umul([Q(1), Q(sign)], sig), -1)
    rc = umono_to_cheb([Q(v) for v in r])
    rmin = rc[0] - sum((abs(v) for v in rc[1:]), Q(0))
    eps = (-rmin / pr["s0"]) if rmin < 0 else Q(0)
    return eps, rmin


def verify(ct, log=None):
    """The bound B of the certificate and the numbers it is made of (all exact)."""
    res = {}
    # triple types
    tsum, tl1, tmax = Q(0), Q(0), Q(0)
    per_type = []
    for t in ct.triples:
        P = triple_poly(ct, t)
        cT, l1 = lower_bound_box(P)
        cnt = ct.ntriples(t)
        tsum += cnt * cT
        tl1 += cnt * l1
        tmax = max(tmax, l1)
        per_type.append((t, cnt, cT, l1))
        if log:
            log(f"  triple type {t}: count {cnt}, c = {float(cT):+.12e}, non-constant part {float(l1):.3e}")
    res["triple_sum"], res["triple_l1"], res["triple_l1_max"] = tsum, tl1, tmax
    # rho^T F_0 rho for every class
    rsum = Q(0)
    for (a, k), blk in ct.root.items():
        if k == 0:
            gs = [j for j, (cl, _) in enumerate(blk["feats"]) if cl == "g"]
            rsum += ct.sizes[a] * Q(sum(blk["F"][g][h] for g in gs for h in gs), blk["den"])
    res["root_sum"] = rsum
    # two-point terms
    zsum = Q(0)
    for n, z in ct.zon.items():
        zsum += Q(sum(ct.sizes[a] * z["Cm"][a][a] for a in range(ct.C)), z["den"])
    res["zonal_sum"] = zsum
    # minorant conditions
    msum, mmax = Q(0), Q(0)
    per_pair = []
    for (a, b) in ct.edges:
        K = pair_poly(ct, a, b)
        eps, rmin = minorant_loss(ct, a, b, K)
        msum += ct.npairs(a, b) * eps
        mmax = max(mmax, eps)
        per_pair.append(((a, b), ct.npairs(a, b), eps, rmin))
        if log:
            log(f"  pair type ({a}, {b}): pairs {ct.npairs(a, b)}, eps = {float(eps):.3e}, remainder >= {float(rmin):+.3e}")
    res["minor_sum"], res["minor_max"] = msum, mmax
    res["bound"] = tsum - rsum - zsum - msum
    res["per_type"], res["per_pair"] = per_type, per_pair
    return res


# ---------------------------------------------------------------------------------------------- output
def dec_floor(x, digits=15):
    """The largest decimal number with `digits` digits after the point that is <= x, as a string."""
    f = as_fraction(x)
    n = (f.numerator * 10 ** digits) // f.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // 10 ** digits}.{n % 10 ** digits:0{digits}d}"


def dec_ceil(x, digits=15):
    f = as_fraction(x)
    n = -((-f.numerator * 10 ** digits) // f.denominator)
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // 10 ** digits}.{n % 10 ** digits:0{digits}d}"


def sci(x):
    return f"{float(as_fraction(x)):.6e}"


def penalty_form(ct):
    """If every added polynomial is -c (t - tau)^2 with one c: (c, {pair: tau}); else None."""
    c0, taus = None, {}
    for e in ct.edges:
        ex = ct.pair[e]["extra"]
        if len(ex) != 3 or ex[2] >= 0:
            return None
        c = -ex[2]
        tau = ex[1] / (2 * c)
        if ex[0] != -c * tau * tau or (c0 is not None and c != c0):
            return None
        c0 = c
        taus[e] = tau
    return c0, taus


def compare_cfg(ct, path):
    cfg = json.load(open(path))
    need(list(cfg["class_sizes"]) == ct.sizes, "--cfg: the class sizes differ")
    pb = {tuple(sorted(map(int, k.split(",")))): v for k, v in cfg["pair_bounds"].items()}
    need(set(pb) == set(ct.edges), "--cfg: the pair types differ")
    for e in ct.edges:
        lo, hi = (rat(x, "--cfg bound") for x in pb[e])
        need(lo == ct.pair[e]["lo"] and hi == ct.pair[e]["hi"], f"--cfg: the interval of the pair type {e} differs")
    ex = {tuple(sorted(map(int, k.split(",")))): v for k, v in cfg.get("pair_extra", {}).items()}
    worst = 0.0
    for e in ct.edges:
        mine = [float(as_fraction(x)) for x in ct.pair[e]["extra"]]
        theirs = [float(x) for x in ex.get(e, [])]
        n = max(len(mine), len(theirs))
        mine += [0.0] * (n - len(mine))
        theirs += [0.0] * (n - len(theirs))
        worst = max([worst] + [abs(x - y) for x, y in zip(mine, theirs)])
    return cfg.get("name"), worst


def main(argv):
    if not __debug__:
        print("check16.py: refusing to run with python -O", file=sys.stderr)
        return 2
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("cert")
    ap.add_argument("--upper", default=None)
    ap.add_argument("--target", default=None)
    ap.add_argument("--cfg", default=None)
    ap.add_argument("--report", default=None)
    ap.add_argument("--pure", action="store_true")
    ap.add_argument("--types", action="store_true")
    ap.add_argument("--plain", action="store_true",
                    help="refuse a certificate that adds polynomials to the potential (its bound would not be one for E)")
    a = ap.parse_args(argv)
    t0 = time.time()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)                    # long integers are read and printed without a limit of digits
    own = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    if not a.pure:
        use_gmpy2()
    raw = open(a.cert, "rb").read()                      # read once; the checksum is that of the bytes that are parsed
    sha = hashlib.sha256(raw).hexdigest()
    try:
        try:
            data = gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw
            obj = json.loads(data)
        except (ValueError, OSError, EOFError) as ex:
            raise Reject(f"the file cannot be read as JSON ({type(ex).__name__})")
        del data
        ct = Cert(obj)
        del obj
        t1 = time.time()
        # --plain (1 December 2026, after the review exact/REVIEW.md, finding 1): a certificate may state polynomials that
        # are added to the potential (the penalty of the inner cells); its bound is then one for f + extra, not for E, and
        # the exit status did not show it.  For an exclusion the caller passes --plain: any nonzero added coefficient,
        # in the certificate or in the cell file of --cfg, is refused.
        if a.plain:
            need(not any(as_fraction(x) != 0 for e in ct.edges for x in ct.pair[e]["extra"]),
                 "--plain: the certificate adds polynomials to the potential, so its bound is not a bound for the energy")
        res = verify(ct, log=print if a.types else None)
        cfgname = cfgdiff = cfgsha = None
        if a.cfg:
            cfgname, cfgdiff = compare_cfg(ct, a.cfg)
            cfgsha = hashlib.sha256(open(a.cfg, "rb").read()).hexdigest()
            if a.plain:
                need(not any(float(x) != 0.0 for v in json.load(open(a.cfg)).get("pair_extra", {}).values() for x in v),
                     "--plain: the cell file of --cfg has added polynomials")
    except Reject as ex:
        print(f"REJECTED: {ex}")
        return 2
    t2 = time.time()
    B = res["bound"]
    print(f"certificate {a.cert}")
    print(f"  sha256 {sha}")
    print(f"  name {ct.name}; {ct.N} points in {ct.C} classes {ct.sizes}; {len(ct.edges)} pair types, {len(ct.triples)} triple types")
    print(f"  arithmetic: {BACKEND}; checker sha256 {own}")
    pen = penalty_form(ct)
    if pen:
        print(f"  the added polynomials are -c (t - tau_ab)^2 with c = {as_fraction(pen[0])}: the bound is a bound for E - c sum (t - tau)^2")
    elif any(ct.pair[e]["extra"] for e in ct.edges):
        print("  some pair types have an added polynomial: the bound is a bound for the sum of f + extra")
    else:
        print("  no added polynomials: the bound is a bound for the energy E")
    if cfgname is not None:
        print(f"  cell compared with {a.cfg} ({cfgname}): class sizes and intervals equal; added polynomials differ by at most {cfgdiff:.3e} in a coefficient")
        print(f"  cell file sha256 {cfgsha}")
    print(f"  sum of the constants of the triple types      {dec_floor(res['triple_sum'])}   (non-constant parts absorbed: {sci(res['triple_l1'])}, largest {sci(res['triple_l1_max'])})")
    print(f"  minus rooted diagonal terms                   {dec_ceil(res['root_sum'])}")
    print(f"  minus two-point terms (trace)                 {dec_ceil(res['zonal_sum'])}")
    print(f"  minus minorant corrections                    {dec_ceil(res['minor_sum'])}   (largest eps {sci(res['minor_max'])})")
    print(f"CERTIFIED LOWER BOUND  B >= {dec_floor(B)}")
    status = 0
    out = dict(format=FORMAT, certificate=a.cert, certificate_sha256=sha, checker_sha256=own, python=sys.version.split()[0],
               arithmetic=BACKEND, name=ct.name, N=ct.N, class_sizes=ct.sizes, pair_types=len(ct.edges), triple_types=len(ct.triples),
               bound=str(as_fraction(B)), bound_floor=dec_floor(B), triple_sum=dec_floor(res["triple_sum"]),
               triple_nonconstant_l1=sci(res["triple_l1"]), root_sum=dec_ceil(res["root_sum"]), zonal_sum=dec_ceil(res["zonal_sum"]),
               minor_sum=dec_ceil(res["minor_sum"]), minor_eps_max=sci(res["minor_max"]),
               penalty_c=str(as_fraction(pen[0])) if pen else None,
               penalty_tau={f"{e[0]},{e[1]}": str(as_fraction(v)) for e, v in pen[1].items()} if pen else None,
               cfg=a.cfg, cfg_name=cfgname, cfg_extra_difference=cfgdiff, cfg_sha256=cfgsha, plain=bool(a.plain),
               added_polynomials="penalty" if pen else ("other" if any(as_fraction(x) != 0 for e in ct.edges for x in ct.pair[e]["extra"]) else "none"))
    if a.upper:
        up = rat(a.upper, "--upper")
        print(f"  upper {a.upper}:  upper - B <= {dec_ceil(up - B, 18)}  ({sci(up - B)})")
        out.update(upper=a.upper, upper_minus_bound=dec_ceil(up - B, 18))
    if a.target:
        tg = rat(a.target, "--target")
        ok = B > tg
        print(f"  target {a.target}:  B - target >= {dec_floor(B - tg, 18)}  ({sci(B - tg)})   {'B > target: PROVED' if ok else 'B > target: NOT PROVED'}")
        out.update(target=a.target, bound_minus_target=dec_floor(B - tg, 18), target_proved=bool(ok))
        if not ok:
            status = 1
    try:
        import resource
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    except ImportError:
        rss = float("nan")
    print(f"  time: read {t1 - t0:.1f} s, check {t2 - t1:.1f} s; peak memory {rss:.0f} MB")
    out.update(read_s=round(t1 - t0, 2), check_s=round(t2 - t1, 2), maxrss_mb=round(rss, 1))
    if a.report:
        with open(a.report, "w") as fh:
            json.dump(out, fh, indent=1)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
