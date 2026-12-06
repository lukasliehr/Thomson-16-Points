#!/usr/bin/env python3
"""Reviewer's independent library (floating point, standard library only).  It does NOT import check16.py.

Everything here is written from STATEMENT.md (Sections 1 to 4) and from the geometry, not from the checker's code:

  FC(obj)                     a float view of a certificate, read directly from the JSON object
  FC.K(a, b, t)               the pair polynomial K_ab of Section 3, step 4, evaluated at an inner product t
  FC.PT(T, u, v, t)           the polynomial P_T of Section 3, step 1, evaluated at three inner products
  FC.lhs2(T, u, v, t)         shares minus twice the three rooted forms (the left side of (2))
  FC.sos(T, u, v, t)          sum of w * sigma over the blocks of the triple type
  FC.W(X)                     sum over all points x and all orders k of W_k(x), from tangent planes and complex numbers
  FC.zonal_double(X)          sum_n sum_{x, y} C^(n)_{cl x, cl y} P_n(<x, y>), the pairs x = y included
  FC.bound_float(...)         the number B of Section 3, recomputed in floating point by Chebyshev interpolation
  energy, in_cell, ...        configurations
"""
import gzip
import itertools
import json
import math
import random
from fractions import Fraction
from math import comb


def load_json(path):
    raw = open(path, "rb").read()
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    return json.loads(raw)


def fr(x):
    return Fraction(x)


def dy(o):
    e = o["e"]
    return [[math.ldexp(float(v), -e) for v in row] for row in o["m"]]


def chebs(n, x):
    T = [1.0, x]
    for _ in range(2, n + 1):
        T.append(2.0 * x * T[-1] - T[-2])
    return T


def legendre(n, t):
    """P_n(t) by the three-term recurrence (written independently of the checker)."""
    if n == 0:
        return 1.0
    p0, p1 = 1.0, t
    for m in range(1, n):
        p0, p1 = p1, ((2 * m + 1) * t * p1 - m * p0) / (m + 1)
    return p1


def mexps(deg):
    """Order of the basis T_i T_j T_k, i + j + k <= deg, as STATEMENT.md / the format gives it: by total degree, then
    lexicographically.  (Soundness does not depend on the order; the comparison of P_T with the checker does.)"""
    out = []
    for d in range(deg + 1):
        for i in range(d + 1):
            for j in range(d - i + 1):
                out.append((i, j, d - i - j))
    return out


def edge(a, b):
    return (a, b) if a <= b else (b, a)


class FC:
    def __init__(self, obj):
        self.obj = obj
        self.sizes = list(obj["class_sizes"])
        self.C = len(self.sizes)
        self.N = sum(self.sizes)
        self.cls = [a for a, n in enumerate(self.sizes) for _ in range(n)]
        self.pair = {}
        for rec in obj["pairs"]:
            lo, hi = fr(rec["lo"]), fr(rec["hi"])
            self.pair[(rec["a"], rec["b"])] = dict(
                lo=float(lo), hi=float(hi), lo_q=lo, hi_q=hi,
                extra=[float(fr(x)) for x in rec.get("extra", [])], extra_q=[fr(x) for x in rec.get("extra", [])],
                s0=float(fr(rec["s0"])), s1=float(fr(rec["s1"])), s0_q=fr(rec["s0"]), s1_q=fr(rec["s1"]),
                shares={int(c): [math.ldexp(float(m), -v["e"]) for m in v["c"]] for c, v in rec.get("shares", {}).items()},
                minor={k: dy(v) for k, v in rec.get("minor", {}).items()})
        self.root = {}
        for r in obj.get("roots", []):
            Y = dy(r["Y"])
            n = len(Y)
            F = [[sum(p * q for p, q in zip(Y[i], Y[j])) for j in range(n)] for i in range(n)]
            self.root[(r["a"], r["k"])] = (r["feats"], Y, F)
        self.kmax = max((k for _, k in self.root), default=-1)
        self.zon = {}
        for z in obj.get("zonal", []):
            V = dy(z["V"])
            self.zon[z["n"]] = [[sum(p * q for p, q in zip(V[i], V[j])) for j in range(self.C)] for i in range(self.C)]
        self.sosb = {}
        for t in obj.get("triples", []):
            self.sosb[tuple(t["t"])] = [(b["w"], b["deg"], dy(b["U"])) for b in t["blocks"]]
        self.edges = [(a, b) for a in range(self.C) for b in range(a, self.C) if a != b or self.sizes[a] >= 2]
        self.ttypes = [t for t in itertools.combinations_with_replacement(range(self.C), 3)
                       if all(t.count(i) <= self.sizes[i] for i in set(t))]
        self._fidx = {}

    # ------------------------------------------------------------------ counting
    def mult(self, a, b, c):
        return self.sizes[c] - (1 if c == a else 0) - (1 if c == b else 0)

    def npairs(self, a, b):
        return self.sizes[a] * (self.sizes[a] - 1) // 2 if a == b else self.sizes[a] * self.sizes[b]

    def ntriples(self, T):
        out = 1
        for c in set(T):
            out *= comb(self.sizes[c], T.count(c))
        return out

    # ------------------------------------------------------------------ small evaluations
    def box(self, a, b, t):
        pr = self.pair[edge(a, b)]
        return (2.0 * t - pr["lo"] - pr["hi"]) / (pr["hi"] - pr["lo"])

    def share(self, a, b, c, t):
        """p^c_ab(t)."""
        co = self.pair[edge(a, b)]["shares"].get(c)
        if not co:
            return 0.0
        T = chebs(max(1, len(co) - 1), self.box(a, b, t))
        return sum(cj * T[j] for j, cj in enumerate(co))

    def feat_idx(self, a, k, b):
        """Indices and Chebyshev degrees of the features of the block (a, k) that are not zero at an endpoint of class b."""
        key = (a, k, b)
        if key not in self._fidx:
            feats = self.root[(a, k)][0]
            self._fidx[key] = [(j, -1) if f == ["g"] else (j, f[1]) for j, f in enumerate(feats) if f == ["g"] or f[0] == b]
        return self._fidx[key]

    def phi(self, a, k, b, u):
        """The nonzero entries of phi^{a,k} at an endpoint of class b with inner product u: list of (index, value)."""
        idx = self.feat_idx(a, k, b)
        if not idx:
            return []
        T = chebs(max(1, max(d for _, d in idx)), self.box(a, b, u))
        return [(j, 1.0 if d < 0 else T[d]) for j, d in idx]

    def bil(self, a, k, pb, pc):
        F = self.root[(a, k)][2]
        return sum(vb * vc * F[jb][jc] for jb, vb in pb for jc, vc in pc)

    def S(self, a, b, c, u, v, t):
        """The rooted form S_a(b, c)(u, v, t) = sum_k Q_k(u, v, t) phi_b(u)^T F^a_k phi_c(v)."""
        q0, q1 = 1.0, t - u * v
        w = (1.0 - u * u) * (1.0 - v * v)
        tot = 0.0
        for k in range(self.kmax + 1):
            if k == 0:
                qk = 1.0
            elif k == 1:
                qk = q1
            else:
                q0, q1 = q1, 2.0 * (t - u * v) * q1 - w * q0
                qk = q1
            if (a, k) in self.root:
                tot += qk * self.bil(a, k, self.phi(a, k, b, u), self.phi(a, k, c, v))
        return tot

    def lhs2(self, T, u, v, t):
        a, b, c = T
        val = self.share(a, b, c, u) + self.share(a, c, b, v) + self.share(b, c, a, t)
        val -= 2.0 * (self.S(a, b, c, u, v, t) + self.S(b, a, c, u, t, v) + self.S(c, a, b, v, t, u))
        return val

    def sos(self, T, u, v, t):
        a, b, c = T
        x, y, z = self.box(a, b, u), self.box(a, c, v), self.box(b, c, t)
        tot = 0.0
        blocks = self.sosb.get(T, [])
        if not blocks:
            return 0.0
        dmax = max(1, max(d for _, d, _ in blocks))
        Tx, Ty, Tz = chebs(dmax, x), chebs(dmax, y), chebs(dmax, z)
        for w, deg, U in blocks:
            bas = [Tx[i] * Ty[j] * Tz[k] for (i, j, k) in mexps(deg)]
            if len(bas) != len(U):
                raise ValueError("block size")
            r = len(U[0]) if U else 0
            sig = 0.0
            for col in range(r):
                s = 0.0
                for p in range(len(bas)):
                    s += U[p][col] * bas[p]
                sig += s * s
            if w == "one":
                wv = 1.0
            elif w == "det":
                wv = 1.0 + 2.0 * u * v * t - u * u - v * v - t * t
            else:
                q = (x, y, z)[int(w[2])]
                wv = 1.0 + q if w[:2] == "lo" else 1.0 - q
            tot += wv * sig
        return tot

    def PT(self, T, u, v, t):
        return self.lhs2(T, u, v, t) - self.sos(T, u, v, t)

    def r_arrow(self, a, b, t):
        """r_{a -> b}(t) = 2 rho^T F^a_0 phi^{a,0}_b(t) + sum_k (1 - t^2)^k phi^{a,k}_b(t)^T F^a_k phi^{a,k}_b(t)."""
        tot = 0.0
        for k in range(self.kmax + 1):
            if (a, k) not in self.root:
                continue
            p = self.phi(a, k, b, t)
            tot += (1.0 - t * t) ** k * self.bil(a, k, p, p)
            if k == 0:
                feats, Y, F = self.root[(a, 0)]
                gs = [j for j, f in enumerate(feats) if f == ["g"]]
                tot += 2.0 * sum(F[g][j] * vj for g in gs for j, vj in p)
        return tot

    def r_diag(self, a):
        if (a, 0) not in self.root:
            return 0.0
        feats, Y, F = self.root[(a, 0)]
        gs = [j for j, f in enumerate(feats) if f == ["g"]]
        return sum(F[g][h] for g in gs for h in gs)

    def K(self, a, b, t):
        pr = self.pair[(a, b)]
        val = sum(self.mult(a, b, c) * self.share(a, b, c, t) for c in pr["shares"])
        val += self.r_arrow(a, b, t) + self.r_arrow(b, a, t)
        val -= sum(e * t ** i for i, e in enumerate(pr["extra"]))
        for n, Cn in self.zon.items():
            val += 2.0 * Cn[a][b] * legendre(n, t)
        return val

    def extra(self, a, b, t):
        return sum(e * t ** i for i, e in enumerate(self.pair[edge(a, b)]["extra"]))

    # ------------------------------------------------------------------ geometry
    def W(self, X):
        """sum_x sum_k W_k(x) with W_k(x) = w_k(x)^* F w_k(x), w_k(x) = [k = 0] rho + sum_{y != x} phi(y) zeta_y^k."""
        N = self.N
        tot = 0.0
        for xi in range(N):
            a = self.cls[xi]
            x = X[xi]
            # an orthonormal basis of the plane orthogonal to x
            h = min(range(3), key=lambda q: abs(x[q]))
            aux = [0.0, 0.0, 0.0]
            aux[h] = 1.0
            e1 = cross(x, aux)
            n1 = math.sqrt(dot(e1, e1))
            e1 = [q / n1 for q in e1]
            e2 = cross(x, e1)
            zs = [complex(dot(X[yi], e1), dot(X[yi], e2)) for yi in range(N)]
            for k in range(self.kmax + 1):
                if (a, k) not in self.root:
                    continue
                feats, Y, F = self.root[(a, k)]
                w = [0j] * len(feats)
                if k == 0:
                    for j, f in enumerate(feats):
                        if f == ["g"]:
                            w[j] += 1.0
                for yi in range(N):
                    if yi == xi:
                        continue
                    zk = zs[yi] ** k
                    for j, val in self.phi(a, k, self.cls[yi], dot(x, X[yi])):
                        w[j] += val * zk
                # w^* F w through the factor Y (so that nonnegativity is visible): |Y^T w|^2
                for col in range(len(Y[0]) if Y else 0):
                    s = 0j
                    for j in range(len(feats)):
                        s += Y[j][col] * w[j]
                    tot += s.real * s.real + s.imag * s.imag
        return tot

    def zonal_double(self, X):
        tot = 0.0
        N = self.N
        for n, Cn in self.zon.items():
            for i in range(N):
                for j in range(N):
                    t = 1.0 if i == j else dot(X[i], X[j])
                    tot += Cn[self.cls[i]][self.cls[j]] * legendre(n, t)
        return tot

    def zonal_trace(self):
        return sum(self.sizes[a] * Cn[a][a] for Cn in self.zon.values() for a in range(self.C))

    # ------------------------------------------------------------------ the number B, recomputed in floating point
    def cT_float(self, T, n):
        """(c_T, sum of |non-constant Chebyshev coefficients|, largest |coefficient| with an index n - 1) of P_T by
        interpolation at n Chebyshev nodes per variable (exact for degree <= n - 1 in every variable)."""
        a, b, c = T
        pa, pb, pc = self.pair[edge(a, b)], self.pair[edge(a, c)], self.pair[edge(b, c)]
        nodes = [math.cos(math.pi * (j + 0.5) / n) for j in range(n)]
        us = [0.5 * (pa["lo"] + pa["hi"]) + 0.5 * (pa["hi"] - pa["lo"]) * q for q in nodes]
        vs = [0.5 * (pb["lo"] + pb["hi"]) + 0.5 * (pb["hi"] - pb["lo"]) * q for q in nodes]
        ts = [0.5 * (pc["lo"] + pc["hi"]) + 0.5 * (pc["hi"] - pc["lo"]) * q for q in nodes]
        vals = [[[self.PT(T, u, v, t) for t in ts] for v in vs] for u in us]
        Tn = [chebs(n - 1, q) for q in nodes]            # Tn[node][degree]
        kap = [1.0 / n] + [2.0 / n] * (n - 1)
        # transform along the third, second, first axis
        A = [[[kap[r] * sum(vals[i][j][k] * Tn[k][r] for k in range(n)) for r in range(n)] for j in range(n)] for i in range(n)]
        Bm = [[[kap[q] * sum(A[i][j][r] * Tn[j][q] for j in range(n)) for r in range(n)] for q in range(n)] for i in range(n)]
        Cm = [[[kap[p] * sum(Bm[i][q][r] * Tn[i][p] for i in range(n)) for r in range(n)] for q in range(n)] for p in range(n)]
        c0 = Cm[0][0][0]
        l1 = sum(abs(Cm[p][q][r]) for p in range(n) for q in range(n) for r in range(n)) - abs(c0)
        top = max(abs(Cm[p][q][r]) for p in range(n) for q in range(n) for r in range(n) if n - 1 in (p, q, r))
        return c0 - l1, l1, top

    def eps_float(self, a, b, M=64):
        """(eps_ab, r_min, largest |Chebyshev coefficient| of r in the top quarter) of Section 3, step 5, by interpolation of
        r(xi) at M Chebyshev nodes."""
        pr = self.pair[(a, b)]
        s0, s1 = pr["s0"], pr["s1"]
        nodes = [math.cos(math.pi * (j + 0.5) / M) for j in range(M)]
        vals = []
        for xi in nodes:
            s = 0.5 * (s0 + s1) + 0.5 * (s1 - s0) * xi
            t = 1.0 - 0.5 * s * s
            r = 1.0 - s * self.K(a, b, t)
            Tx = None
            for key, sign in (("lo", 1.0), ("hi", -1.0)):
                V = pr["minor"].get(key)
                if not V or not V[0]:
                    continue
                if Tx is None or len(Tx) < len(V):
                    Tx = chebs(max(1, len(V) - 1), xi)
                sig = 0.0
                for col in range(len(V[0])):
                    q = 0.0
                    for j in range(len(V)):
                        q += V[j][col] * Tx[j]
                    sig += q * q
                r -= (1.0 + sign * xi) * sig
            vals.append(r)
        co = []
        for p in range(M):
            kap = (1.0 if p == 0 else 2.0) / M
            co.append(kap * sum(vals[j] * math.cos(math.pi * p * (j + 0.5) / M) for j in range(M)))
        rmin = co[0] - sum(abs(q) for q in co[1:])
        eps = max(0.0, -rmin) / s0
        return eps, rmin, max(abs(q) for q in co[3 * M // 4:])

    # ------------------------------------------------------------------ configurations
    def in_cell(self, X, tol=0.0):
        """(inside, least distance of an inner product to an end of its interval; negative: outside)."""
        worst = float("inf")
        for i in range(self.N):
            for j in range(i + 1, self.N):
                pr = self.pair[edge(self.cls[i], self.cls[j])]
                t = dot(X[i], X[j])
                worst = min(worst, t - pr["lo"], pr["hi"] - t)
        return worst >= tol, worst

    def value(self, X):
        """sum over pairs of f + extra (the left side of Theorem 1)."""
        tot = 0.0
        for i in range(self.N):
            for j in range(i + 1, self.N):
                t = dot(X[i], X[j])
                tot += 1.0 / math.sqrt(2.0 - 2.0 * t) + self.extra(self.cls[i], self.cls[j], t)
        return tot


# ---------------------------------------------------------------------- vectors, energy
def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def normalize(X):
    out = []
    for p in X:
        n = math.sqrt(dot(p, p))
        out.append([p[0] / n, p[1] / n, p[2] / n])
    return out


def random_points(N, rng):
    out = []
    while len(out) < N:
        p = [rng.gauss(0, 1) for _ in range(3)]
        n = math.sqrt(dot(p, p))
        if n > 1e-6:
            out.append([q / n for q in p])
    return out


def energy(X):
    """Coulomb energy sum_{i<j} 1/|x_i - x_j| from the differences (not from inner products)."""
    tot = 0.0
    N = len(X)
    for i in range(N):
        xi = X[i]
        for j in range(i + 1, N):
            xj = X[j]
            d0, d1, d2 = xi[0] - xj[0], xi[1] - xj[1], xi[2] - xj[2]
            tot += 1.0 / math.sqrt(d0 * d0 + d1 * d1 + d2 * d2)
    return tot


def gram(X):
    N = len(X)
    return [[dot(X[i], X[j]) for j in range(N)] for i in range(N)]
