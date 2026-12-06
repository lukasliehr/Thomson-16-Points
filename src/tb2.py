"""Numerical experiment (not a certificate): the typed three-point bound for N points on S^2 with the
Coulomb potential, in a formulation that an interior-point solver solves to full accuracy.

    python tb2.py CONFIG.json [--threads 1] [--tol 1e-9] [--save OUT.npz] > record.json
    python tb2.py selftest

The mathematical model is that of `N11/sdp/typed_bound.py` (classes, an interval J_ab for every pair
type, rooted kernels of the circle, shares, one identity for every triple type with weights of the
box and the Gram determinant, H_ab <= f on J_ab at grid points).  What is different:

1. Box coordinates.  Every polynomial in the inner product of a pair of type (a,b) is written in
   the Chebyshev polynomials T_i(x_ab), x_ab = (2u - lo - hi)/(hi - lo).  The identities of the
   triple types are compared coefficient by coefficient in the basis T_i(x_u) T_j(x_v) T_k(x_t),
   i + j + k <= D; the bases of the sums of squares are the products of total degree <= deg, the
   weights are 1, 1 +- x, (1 - x^2), det / max|det|.
2. Facial reduction of the root blocks with k = 0.  The constant features of the C endpoint
   classes (and all features of the root itself) are one feature `g` with the value 1 at every
   point: the matrix of the dual has C - 1 kernel vectors otherwise (class sizes are fixed), and a
   root class of size one has no features of its own class.  For k >= 1 a root class of size one has
   no features of its own class (they occur in no identity).  The features with k >= 1 are divided
   by max (1 - u^2)^(k/2) on the interval.
3. The constant coefficients of all shares of a pair type but the last are removed (they are
   equivalent to the constants c_abc of the triple types: 49 redundant equations for the five orbits).
4. The conic program is passed to Clarabel in the form of the moments: the unknowns are the
   multipliers y of the coefficient equations (pseudo-moments) and the weights mu of the grid
   points; the Gram matrices are the dual variables.

All shares are kept as variables; a link equation  sum_c m_c p^c_ab = H_ab - g_a - g_b  for every
pair type replaces the elimination of the last share.
Everything here is floating point: the result is a number, not a proof.
"""
import argparse
import itertools
import json
import os
import resource
import sys
import time
from fractions import Fraction as F
from math import comb

import numpy as np
import scipy.sparse as sp

ESTAR = {11: 40.596450508190605}
S2 = np.sqrt(2.0)


def coulomb(t):
    return (2.0 - 2.0 * np.asarray(t, float)) ** -0.5


def cheb(n, x):
    """T_0, ..., T_n at the points x: array (n + 1,) + x.shape."""
    x = np.asarray(x, float)
    T = np.ones((n + 1,) + x.shape)
    if n >= 1:
        T[1] = x
    for k in range(2, n + 1):
        T[k] = 2 * x * T[k - 1] - T[k - 2]
    return T


def qk(K, u, v, t):
    """Q_0, ..., Q_K at the points (u, v, t): kernels of the circle."""
    A, W = t - u * v, (1 - u * u) * (1 - v * v)
    Q = np.ones((K + 1,) + np.shape(u))
    if K >= 1:
        Q[1] = A
    for k in range(2, K + 1):
        Q[k] = 2 * A * Q[k - 1] - W * Q[k - 2]
    return Q


def svec_rows(M):
    """Coefficients for the scaled upper triangle (column-major) of a symmetric matrix variable from the
    array M (points, n, n) of coefficient matrices (not necessarily symmetric)."""
    n = M.shape[1]
    S = (M + M.transpose(0, 2, 1)) / 2
    iu, ju = np.triu_indices(n)
    order = np.lexsort((iu, ju))
    iu, ju = iu[order], ju[order]
    R = S[:, iu, ju].copy()
    R[:, iu != ju] *= S2
    return R


def unsvec(x, n):
    M = np.zeros((n, n))
    iu, ju = np.triu_indices(n)
    order = np.lexsort((iu, ju))
    iu, ju = iu[order], ju[order]
    val = np.array(x, float).copy()
    val[iu != ju] /= S2
    M[iu, ju] = val
    M[ju, iu] = val
    return M


def box_coord(J, w):
    lo, hi = J
    return (2.0 * np.asarray(w, float) - lo - hi) / (hi - lo)


def mexps(deg):
    """Exponents (i, j, k) with i + j + k <= deg, ordered by total degree."""
    return sorted((e for e in itertools.product(range(deg + 1), repeat=3) if sum(e) <= deg), key=lambda e: (sum(e), e))


class Model:
    def __init__(self, cfg, grid=200):
        self.cfg = cfg
        self.D = D = int(cfg["D"])
        self.d = D // 2
        assert D % 2 == 0 and D >= 4
        self.sizes = list(cfg["class_sizes"])
        self.C = len(self.sizes)
        self.N = sum(self.sizes)
        self.bounds = {tuple(sorted(map(int, k.split(",")))): tuple(float(F(x)) for x in v)
                       for k, v in cfg["pair_bounds"].items()}
        self.edges = [e for e in itertools.combinations_with_replacement(range(self.C), 2)
                      if e[0] != e[1] or self.sizes[e[0]] >= 2]
        self.triples = [a for a in itertools.combinations_with_replacement(range(self.C), 3)
                        if all(a.count(i) <= self.sizes[i] for i in range(self.C))]
        self.box_products = cfg.get("box_products", False)
        self.cuts = {tuple(map(int, k.split(","))): [{tuple(map(int, e.split(","))): float(F(c)) for e, c in p.items()}
                                                     for p in cuts] for k, cuts in cfg.get("extra_cuts", {}).items()}
        self.fcap = {tuple(sorted(map(int, k.split(",")))): int(v) for k, v in cfg.get("feature_cap", {}).items()}
        self.use_det = cfg.get("det", True)
        self.use_fscale = cfg.get("fscale", True)
        self.minorant = cfg.get("minorant", "sos")          # "sos": 1 - s H(1 - s^2/2) >= 0 exactly; "grid": H <= f at points
        # N16 change (27 Nov 2026): degree of the minorant identities.  With "minor_deg": Dm > D the identity
        # (1 + xi) sigma_1 + (1 - xi) sigma_2 + s K(1 - s^2/2) = 1 holds for polynomials K of degree up to Dm, so that
        # terms of degree above D (two-point terms of tby.py) can be added to the pair polynomial H.  Default: Dm = D.
        self.Dm = int(cfg.get("minor_deg", D))
        assert self.Dm >= D
        self.grid = grid
        self.rhsd = {}
        # registries
        self.psd, self.psd_by, self.npsd = [], {}, 0
        self.free, self.nfree = {}, 0
        self.eqs, self.eq_by, self.neq = [], {}, 0
        self.Bp, self.Bf = ([], [], []), ([], [], [])
        self.objp, self.objf = {}, {}
        self.exps = mexps(D)
        self.rowid = -np.ones((D + 1, D + 1, D + 1), dtype=np.int64)
        for r, e in enumerate(self.exps):
            self.rowid[e] = r
        M = D + 1
        self.xs = np.cos((np.arange(M) + 0.5) * np.pi / M)
        Tn = cheb(D, self.xs) * (np.where(np.arange(D + 1) == 0, 1.0, 2.0) / M)[:, None]
        self.P1 = Tn                                                          # (D + 1, M): values -> coefficients
        self.P3 = np.array([np.einsum("a,b,c->abc", Tn[i], Tn[j], Tn[k]).ravel() for i, j, k in self.exps])
        G = np.array(list(itertools.product(range(M), repeat=3)))
        self.X3 = [self.xs[G[:, q]] for q in range(3)]
        self._build()

    # ---- registries
    def _newpsd(self, name, n, **meta):
        blk = dict(name=name, n=n, off=self.npsd, **meta)
        self.psd.append(blk)
        self.psd_by[name] = blk
        self.npsd += n * (n + 1) // 2
        return blk

    def _newfree(self, name, size):
        self.free[name] = (self.nfree, size)
        self.nfree += size
        return self.free[name][0]

    def _neweq(self, name, n, **meta):
        e = dict(name=name, off=self.neq, n=n, **meta)
        self.eqs.append(e)
        self.eq_by[name] = e
        self.neq += n
        return e

    @staticmethod
    def _add(acc, rows, cols, vals):
        rows, cols, vals = np.broadcast_arrays(np.asarray(rows, np.int64), np.asarray(cols, np.int64), np.asarray(vals, float))
        acc[0].append(rows.ravel()); acc[1].append(cols.ravel()); acc[2].append(vals.ravel())

    def _add_dense(self, acc, row_off, col_off, Mx, tol=1e-13):
        r, c = np.nonzero(np.abs(Mx) > tol)
        if len(r):
            self._add(acc, r + row_off, c + col_off, Mx[r, c])

    # ---- classes, shares
    def avail(self, a, b):
        return [(c, self.sizes[c] - (c == a) - (c == b)) for c in range(self.C) if self.sizes[c] - (c == a) - (c == b) > 0]

    def pairs(self, a, b):
        return comb(self.sizes[a], 2) if a == b else self.sizes[a] * self.sizes[b]

    def share_cols(self, a, b, c):
        """Columns of the Chebyshev coefficients 0..D of the share p^c_ab (-1: the coefficient is not a variable)."""
        off, size = self.free[f"p_{a}_{b}_{c}"]
        if size == self.D + 1:
            return off + np.arange(self.D + 1)
        return np.concatenate([[-1], off + np.arange(self.D)])

    # ---- features of the rooted forms
    def has(self, a, b):
        return b != a or self.sizes[a] >= 2

    def fdeg(self, a, b, k):
        m = self.d - k
        return min(m, self.fcap.get(tuple(sorted((a, b))), m))

    def feats(self, a, k):
        L = [("g", 0)] if k == 0 else []
        for b in range(self.C):
            if self.has(a, b):
                L += [(b, i) for i in range(1 if k == 0 else 0, self.fdeg(a, b, k) + 1)]
        return L

    def fscale(self, a, b, k):
        if not self.use_fscale:
            return 1.0
        lo, hi = self.bounds[tuple(sorted((a, b)))]
        m = 1.0 if lo <= 0.0 <= hi else 1.0 - min(lo * lo, hi * hi)
        return m ** (k / 2.0)

    def phi(self, a, b, k, U):
        """Feature vectors (points, order of F^a_k) of an endpoint of class b with inner product U to the root."""
        blk = self.Fblk[a][k]
        out = np.zeros((len(U), blk["n"]))
        T = cheb(self.d, box_coord(self.bounds[tuple(sorted((a, b)))], U))
        sc = self.fscale(a, b, k)
        for idx, (bb, i) in enumerate(blk["feats"]):
            if bb == "g":
                out[:, idx] = 1.0
            elif bb == b:
                out[:, idx] = T[i] / sc
        return out

    # ---- weights of a triple type in the Chebyshev basis of its box
    def det_terms(self, J):
        c = [(lo + hi) / 2 for lo, hi in J]
        r = [(hi - lo) / 2 for lo, hi in J]
        t = {(0, 0, 0): 1.0 + 2 * c[0] * c[1] * c[2] - sum(c[i] ** 2 + r[i] ** 2 / 2 for i in range(3))}
        for i in range(3):
            j, k = [q for q in range(3) if q != i]
            e = [0, 0, 0]; e[i] = 1
            t[tuple(e)] = -2 * c[i] * r[i] + 2 * r[i] * c[j] * c[k]
            e = [0, 0, 0]; e[i] = 2
            t[tuple(e)] = -r[i] ** 2 / 2
            e = [1, 1, 1]; e[i] = 0
            t[tuple(e)] = 2 * r[j] * r[k] * c[i]
        t[(1, 1, 1)] = 2 * r[0] * r[1] * r[2]
        g = np.linspace(-1, 1, 9)
        X = np.array(list(itertools.product(g, repeat=3)))
        w = [c[i] + r[i] * X[:, i] for i in range(3)]
        dv = 1 + 2 * w[0] * w[1] * w[2] - w[0] ** 2 - w[1] ** 2 - w[2] ** 2
        s = float(np.max(np.abs(dv)))
        return {e: v / s for e, v in t.items()}, s

    def cut_terms(self, J, p):
        """A polynomial {exponent: coefficient} in (u, v, t) in the Chebyshev basis of the box, with its scale."""
        from numpy.polynomial import chebyshev as Cb, polynomial as Pl
        out = {}
        for e, cf in p.items():
            per = []
            for ax in range(3):
                lo, hi = J[ax]
                lin = np.array([(lo + hi) / 2, (hi - lo) / 2])
                poly = np.array([1.0])
                for _ in range(e[ax]):
                    poly = Pl.polymul(poly, lin)
                per.append(Cb.poly2cheb(poly))
            for i, ci in enumerate(per[0]):
                for j, cj in enumerate(per[1]):
                    for k, ck in enumerate(per[2]):
                        out[(i, j, k)] = out.get((i, j, k), 0.0) + cf * ci * cj * ck
        s = sum(abs(v) for v in out.values())
        return {e: v / s for e, v in out.items() if abs(v) > 1e-15 * s}, s

    def triple_blocks(self, tr):
        a, b, c = tr
        d = self.d
        J = [self.bounds[(a, b)], self.bounds[(a, c)], self.bounds[(b, c)]]
        blocks = [dict(kind="one", terms={(0, 0, 0): 1.0}, deg=d, scale=1.0)]
        for var in range(3):
            e = tuple(1 if q == var else 0 for q in range(3))
            e2 = tuple(2 if q == var else 0 for q in range(3))
            blocks.append(dict(kind=f"lo{var}", terms={(0, 0, 0): 1.0, e: 1.0}, deg=d - 1, scale=1.0))
            blocks.append(dict(kind=f"hi{var}", terms={(0, 0, 0): 1.0, e: -1.0}, deg=d - 1, scale=1.0))
            if self.box_products:
                blocks.append(dict(kind=f"bp{var}", terms={(0, 0, 0): 0.5, e2: -0.5}, deg=d - 1, scale=1.0))
        if self.use_det:
            terms, s = self.det_terms(J)
            blocks.append(dict(kind="det", terms=terms, deg=d - 2, scale=s))
        for q, p in enumerate(self.cuts.get(tr, [])):
            terms, s = self.cut_terms(J, p)
            blocks.append(dict(kind=f"cut{q}", terms=terms, deg=(self.D - max(sum(e) for e in p)) // 2, scale=s, poly=p))
        return [bl for bl in blocks if bl["deg"] >= 0], J

    def _gram(self, off, blk, terms, E):
        n = len(E)
        pi, qi = np.triu_indices(n)
        cols = blk["off"] + qi * (qi + 1) // 2 + pi
        fac = np.where(pi == qi, 1.0, S2)
        sm, df = E[pi] + E[qi], np.abs(E[pi] - E[qi])
        for w, cw in terms.items():
            opts = []
            for ax in range(3):
                if w[ax] == 0:
                    opts.append([(sm[:, ax], 0.5), (df[:, ax], 0.5)])
                else:
                    opts.append([(sm[:, ax] + w[ax], 0.25), (np.abs(sm[:, ax] - w[ax]), 0.25),
                                 (df[:, ax] + w[ax], 0.25), (np.abs(df[:, ax] - w[ax]), 0.25)])
            for (i0, w0), (i1, w1), (i2, w2) in itertools.product(*opts):
                rows = self.rowid[i0, i1, i2]
                assert rows.min() >= 0
                self._add(self.Bp, off + rows, cols, cw * w0 * w1 * w2 * fac)

    # ---- the model
    def _build(self):
        D, d = self.D, self.d
        # root blocks
        self.Fblk = {}
        for a in range(self.C):
            self.Fblk[a] = {}
            for k in range(d + 1):
                fl = self.feats(a, k)
                self.Fblk[a][k] = self._newpsd(f"F_{a}_{k}", len(fl), kind="root", root=a, k=k, feats=fl) if fl else None
            self.objp[self.Fblk[a][0]["off"]] = -float(self.sizes[a])              # - n_a F^a_0[g, g]
        # pair polynomials and shares
        for a, b in self.edges:
            self._newfree(f"H_{a}_{b}", D + 1)
            av = self.avail(a, b)
            for c, mc in av:
                self._newfree(f"p_{a}_{b}_{c}", D + 1 if c == av[-1][0] else D)
        # link equations: sum_c m_c p^c_ab - H_ab + g_a + g_b = 0
        M = D + 1
        for a, b in self.edges:
            lo, hi = self.bounds[(a, b)]
            eq = self._neweq(f"L_{a}_{b}", D + 1, kind="link", edge=(a, b))
            off = eq["off"]
            w = (lo + hi) / 2 + (hi - lo) / 2 * self.xs
            for c, mc in self.avail(a, b):
                cols = self.share_cols(a, b, c)
                j = np.nonzero(cols >= 0)[0]
                self._add(self.Bf, off + j, cols[j], float(mc))
            self._add(self.Bf, off + np.arange(D + 1), self.free[f"H_{a}_{b}"][0] + np.arange(D + 1), -1.0)
            for root, other in ((a, b), (b, a)):
                for k in range(d + 1):
                    blk = self.Fblk[root][k]
                    if blk is None:
                        continue
                    f = self.phi(root, other, k, w)
                    if k == 0:
                        eg = np.zeros_like(f); eg[:, 0] = 1.0
                        Cm = eg[:, :, None] * f[:, None, :] + f[:, :, None] * eg[:, None, :] + f[:, :, None] * f[:, None, :]
                    else:
                        Cm = ((1 - w * w) ** k)[:, None, None] * f[:, :, None] * f[:, None, :]
                    self._add_dense(self.Bp, off, blk["off"], self.P1 @ svec_rows(Cm))
        # triple identities: rows = coefficients of  sum g sigma_g - lhs
        self.counts, self.tinfo = {}, {}
        for tr in self.triples:
            a, b, c = tr
            tag = "_".join(map(str, tr))
            blocks, J = self.triple_blocks(tr)
            eq = self._neweq("T_" + tag, len(self.exps), kind="triple", tr=tr)
            off = eq["off"]
            cnt = 1
            for col, n in enumerate(self.sizes):
                cnt *= comb(n, tr.count(col))
            self.counts[tr] = cnt
            col = self._newfree("c_" + tag, 1)
            self._add(self.Bf, off + self.rowid[0, 0, 0], col, 1.0)
            self.objf[col] = float(cnt)
            for var, (pa, pb, third) in enumerate(((a, b, c), (a, c, b), (b, c, a))):
                cols = self.share_cols(pa, pb, third)
                for j in range(D + 1):
                    if cols[j] >= 0:
                        e = [0, 0, 0]; e[var] = j
                        self._add(self.Bf, off + self.rowid[tuple(e)], cols[j], -1.0)
            U, V, W = [(lo + hi) / 2 + (hi - lo) / 2 * x for x, (lo, hi) in zip(self.X3, J)]
            for root, e1, e2, A1, A2, A3 in ((a, b, c, U, V, W), (b, a, c, U, W, V), (c, a, b, V, W, U)):
                Q = qk(d, A1, A2, A3)
                for k in range(d + 1):
                    blk = self.Fblk[root][k]
                    if blk is None:
                        continue
                    f1, f2 = self.phi(root, e1, k, A1), self.phi(root, e2, k, A2)
                    R = svec_rows(Q[k][:, None, None] * f1[:, :, None] * f2[:, None, :])
                    nz = np.nonzero(np.abs(R).max(axis=0) > 0)[0]
                    if len(nz):
                        Cf = 2.0 * (self.P3 @ R[:, nz])
                        r, cc = np.nonzero(np.abs(Cf) > 1e-13)
                        self._add(self.Bp, off + r, blk["off"] + nz[cc], Cf[r, cc])
            info = []
            for q, bl in enumerate(blocks):
                E = np.array(mexps(bl["deg"]))
                blk = self._newpsd(f"G_{tag}_{bl['kind']}", len(E), kind="gram", tr=tr, weight=bl["kind"], deg=bl["deg"])
                self._gram(off, blk, bl["terms"], E)
                info.append(dict(bl, name=blk["name"], E=E))
            self.tinfo[tr] = dict(J=J, blocks=info)
        # minorant conditions
        rr, cc, vv, fg, self.gridpts = [], [], [], [], {}
        ng = 0
        for a, b in self.edges:
            lo, hi = self.bounds[(a, b)]
            hcol = self.free[f"H_{a}_{b}"][0]
            if self.minorant == "grid":                                           # f - H >= 0 at points
                th = (np.arange(self.grid) + 0.5) * np.pi / self.grid
                g = np.concatenate([[lo], (lo + hi) / 2 - (hi - lo) / 2 * np.cos(th), [hi]])
                T = cheb(D, box_coord((lo, hi), g)).T                               # (points, D + 1)
                r, c = np.nonzero(np.ones_like(T))
                rr.append(ng + r); cc.append(hcol + c); vv.append(T[r, c])
                fg.append(coulomb(g))
                self.gridpts[(a, b)] = (ng, g)
                ng += len(g)
                continue
            # with s = sqrt(2 - 2u):  (1 + xi) sigma_1 + (1 - xi) sigma_2 + s H(1 - s^2 / 2) = 1,  xi the box coordinate of s
            slo, shi = np.sqrt(2 - 2 * hi), np.sqrt(2 - 2 * lo)
            Dm = self.Dm
            nr = 2 * Dm + 2
            eq = self._neweq(f"M_{a}_{b}", nr, kind="minor", edge=(a, b), sbox=(slo, shi))
            off = eq["off"]
            xi = np.cos((np.arange(nr) + 0.5) * np.pi / nr)
            sv = (slo + shi) / 2 + (shi - slo) / 2 * xi
            Tn = cheb(nr - 1, xi) * (np.where(np.arange(nr) == 0, 1.0, 2.0) / nr)[:, None]
            self._add_dense(self.Bf, off, hcol, Tn @ (sv[None, :] * cheb(D, box_coord((lo, hi), 1 - sv * sv / 2))).T)
            pi, qi = np.triu_indices(Dm + 1)
            fac = np.where(pi == qi, 1.0, S2)
            sm, df = pi + qi, np.abs(pi - qi)
            for sign, nm in ((1.0, "mlo"), (-1.0, "mhi")):
                blk = self._newpsd(f"S_{a}_{b}_{nm}", Dm + 1, kind="minor", edge=(a, b), sign=sign)
                cols = blk["off"] + qi * (qi + 1) // 2 + pi
                for idx, w in ((sm, 0.5), (df, 0.5)):
                    self._add(self.Bp, off + idx, cols, w * fac)
                for idx, w in ((sm + 1, 0.25), (np.abs(sm - 1), 0.25), (df + 1, 0.25), (np.abs(df - 1), 0.25)):
                    self._add(self.Bp, off + idx, cols, sign * w * fac)
            self.rhsd[off] = 1.0
        self.ngrid = ng
        if ng:
            self.E = sp.csr_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(ng, self.nfree))
            self.fgrid = np.concatenate(fg)
        else:
            self.E, self.fgrid = sp.csr_matrix((0, self.nfree)), np.zeros(0)
        self.rhs = np.zeros(self.neq)
        for k, v in self.rhsd.items():
            self.rhs[k] = v
        cat = lambda acc, shape: sp.csr_matrix((np.concatenate(acc[2]), (np.concatenate(acc[0]), np.concatenate(acc[1]))), shape=shape)
        self.BP = cat(self.Bp, (self.neq, self.npsd))
        self.BF = cat(self.Bf, (self.neq, self.nfree))
        self.Bp = self.Bf = None
        self.cpsd = np.zeros(self.npsd)
        for k, v in self.objp.items():
            self.cpsd[k] = v
        self.cfree = np.zeros(self.nfree)
        for k, v in self.objf.items():
            self.cfree[k] = v

    # ---- direct evaluation (for tests and for the analysis)
    def mats(self, vpsd):
        return {blk["name"]: unsvec(vpsd[blk["off"]:blk["off"] + blk["n"] * (blk["n"] + 1) // 2], blk["n"]) for blk in self.psd}

    def uni(self, name, edge, w, vfree, cols=None):
        T = cheb(self.D, box_coord(self.bounds[edge], w))
        if cols is None:
            off, size = self.free[name]
            cols = off + np.arange(size)
        return sum(vfree[c] * T[j] for j, c in enumerate(cols) if c >= 0)

    def rootform(self, mats, root, e1, e2, A1, A2, A3):
        """S_root(e1, e2)(A1, A2, A3) at points."""
        Q = qk(self.d, A1, A2, A3)
        out = np.zeros(len(A1))
        for k in range(self.d + 1):
            blk = self.Fblk[root][k]
            if blk is None:
                continue
            f1, f2 = self.phi(root, e1, k, A1), self.phi(root, e2, k, A2)
            out += Q[k] * np.einsum("mp,pq,mq->m", f1, mats[blk["name"]], f2)
        return out

    def lhs(self, tr, vfree, mats, u, v, t):
        a, b, c = tr
        out = -vfree[self.free["c_" + "_".join(map(str, tr))][0]] * np.ones(len(u))
        for (pa, pb, third), w in zip(((a, b, c), (a, c, b), (b, c, a)), (u, v, t)):
            out += self.uni(None, (pa, pb), w, vfree, self.share_cols(pa, pb, third))
        out -= 2 * (self.rootform(mats, a, b, c, u, v, t) + self.rootform(mats, b, a, c, u, t, v) + self.rootform(mats, c, a, b, v, t, u))
        return out

    def weight(self, tr, bl, u, v, t):
        J = self.tinfo[tr]["J"]
        kind = bl["kind"]
        w = (u, v, t)
        if kind == "one":
            return np.ones(len(u))
        if kind[:2] in ("lo", "hi", "bp"):
            x = box_coord(J[int(kind[2])], w[int(kind[2])])
            return {"lo": 1 + x, "hi": 1 - x, "bp": 1 - x * x}[kind[:2]]
        if kind == "det":
            return (1 + 2 * u * v * t - u * u - v * v - t * t) / bl["scale"]
        return sum(cf * u ** e[0] * v ** e[1] * t ** e[2] for e, cf in bl["poly"].items()) / bl["scale"]

    def basis(self, tr, E, u, v, t):
        J = self.tinfo[tr]["J"]
        Ts = [cheb(self.d, box_coord(J[q], w)) for q, w in enumerate((u, v, t))]
        return Ts[0][E[:, 0]] * Ts[1][E[:, 1]] * Ts[2][E[:, 2]]                 # (order, points)

    def sos(self, tr, mats, u, v, t):
        out = np.zeros(len(u))
        for bl in self.tinfo[tr]["blocks"]:
            Bv = self.basis(tr, bl["E"], u, v, t)
            out += self.weight(tr, bl, u, v, t) * np.einsum("pm,pq,qm->m", Bv, mats[bl["name"]], Bv)
        return out

    def link(self, edge, vfree, mats, w):
        a, b = edge
        out = -self.uni(f"H_{a}_{b}", edge, w, vfree)
        for c, mc in self.avail(a, b):
            out += mc * self.uni(None, edge, w, vfree, self.share_cols(a, b, c))
        one = np.ones(len(w))
        for root, other in ((a, b), (b, a)):
            out += self.rootform(mats, root, other, other, w, w, one)             # (y, y)
            blk = self.Fblk[root][0]
            f = self.phi(root, other, 0, w)
            out += 2 * f @ mats[blk["name"]][0]                                    # (x, y) and (y, x): features of the root are e_g
        return out

    def minor(self, edge, vfree, mats, sv):
        """(1 + xi) sigma_1 + (1 - xi) sigma_2 + s H(1 - s^2/2) at the points s."""
        a, b = edge
        eq = self.eq_by[f"M_{a}_{b}"]
        xi = box_coord(eq["sbox"], sv)
        T = cheb(self.Dm, xi)
        out = sv * self.uni(f"H_{a}_{b}", edge, 1 - sv * sv / 2, vfree)
        for sign, nm in ((1.0, "mlo"), (-1.0, "mhi")):
            out += (1 + sign * xi) * np.einsum("pm,pq,qm->m", T, mats[f"S_{a}_{b}_{nm}"], T)
        return out

    def coef_eval(self, name, r, pts):
        """The polynomial with the Chebyshev coefficients r of the equation block `name` at points."""
        eq = self.eq_by[name]
        rr = r[eq["off"]:eq["off"] + eq["n"]]
        if eq["kind"] == "link":
            return cheb(self.D, box_coord(self.bounds[eq["edge"]], pts)).T @ rr
        if eq["kind"] == "minor":
            return cheb(2 * self.Dm + 1, box_coord(eq["sbox"], pts)).T @ rr
        J = self.tinfo[eq["tr"]]["J"]
        Ts = [cheb(self.D, box_coord(J[q], w)) for q, w in enumerate(pts)]
        E = np.array(self.exps)
        return (Ts[0][E[:, 0]] * Ts[1][E[:, 1]] * Ts[2][E[:, 2]]).T @ rr

    def bound(self, vfree, vpsd):
        return float(self.cfree @ vfree + self.cpsd @ vpsd)


def solve(m, threads=1, tol=1e-10, max_iter=200, method="auto", verbose=False, settings=()):
    """The conic program of the moments: minimize f.mu over (y, mu) with
    BF^T y + E^T mu = c_free,  mu >= 0,  BP^T y - c_psd in the product of the PSD cones."""
    import clarabel
    neq, nfree, npsd, ng = m.neq, m.nfree, m.npsd, m.ngrid
    if ng:
        A = sp.bmat([[m.BF.T, m.E.T], [sp.csr_matrix((ng, neq)), -sp.identity(ng)], [-m.BP.T, sp.csr_matrix((npsd, ng))]], format="csc")
        cones = [clarabel.ZeroConeT(nfree), clarabel.NonnegativeConeT(ng)]
    else:
        A = sp.vstack([m.BF.T, -m.BP.T], format="csc")
        cones = [clarabel.ZeroConeT(nfree)]
    cones += [clarabel.PSDTriangleConeT(blk["n"]) for blk in m.psd]
    b = np.concatenate([m.cfree, np.zeros(ng), -m.cpsd])
    q = np.concatenate([m.rhs, m.fgrid])
    st = clarabel.DefaultSettings()
    st.verbose = verbose
    st.max_iter = max_iter
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    # a run that stalls above `tol` is reported as AlmostSolved if it reached the default tolerance of the solver
    st.reduced_tol_gap_abs = st.reduced_tol_gap_rel = st.reduced_tol_feas = max(tol, 1e-8)
    st.max_threads = threads
    st.chordal_decomposition_enable = False
    if method != "auto":
        st.direct_solve_method = method
    for kv in settings:
        k, v = kv.split("=")
        cur = getattr(st, k)
        setattr(st, k, (v in ("1", "true", "True")) if isinstance(cur, bool) else (type(cur)(float(v)) if not isinstance(cur, str) else v))
    t1 = time.time()
    sol = clarabel.DefaultSolver(sp.csc_matrix((neq + ng, neq + ng)), q, A, b, cones, st).solve()
    t_solve = time.time() - t1
    x, z, s = np.array(sol.x), np.array(sol.z), np.array(sol.s)
    out = dict(status=str(sol.status), iterations=int(sol.iterations), solve_s=t_solve, y=x[:neq], mu=x[neq:],
               vfree=-z[:nfree], slack=z[nfree:nfree + ng], vpsd=z[nfree + ng:], mom=s[nfree + ng:],
               r_prim=float(sol.r_prim), r_dual=float(sol.r_dual), obj_val=float(sol.obj_val), obj_val_dual=float(sol.obj_val_dual),
               A_nnz=int(A.nnz), kkt_n=int(A.shape[0] + A.shape[1]))
    # residuals of the conic program
    out["res_moment_eq"] = float(np.max(np.abs(m.BF.T @ out["y"] + m.E.T @ out["mu"] - m.cfree))) if nfree else 0.0
    out["tol"], out["tol_reduced"] = tol, max(tol, 1e-8)
    return out


def evaluate(m, sol):
    """Values, residuals and the corrected ("safe") bound of a solution."""
    vfree, vpsd, y, mu = sol["vfree"], sol["vpsd"], sol["y"], sol["mu"]
    D = m.D
    pobj = float(m.fgrid @ mu + m.rhs @ y)
    dobj = m.bound(vfree, vpsd)
    r = m.BP @ vpsd + m.BF @ vfree - m.rhs                           # coefficients of the residual polynomials
    mats = m.mats(vpsd)
    moms = m.mats(sol["mom"])
    eig_gram = {n: np.linalg.eigvalsh(M_) for n, M_ in mats.items()}
    eig_mom = {n: np.linalg.eigvalsh(M_) for n, M_ in moms.items()}
    # the corrected bound: residual polynomials bounded by the sum of |coefficients| on the boxes,
    # negative eigenvalues shifted, violation of H <= f on a fine grid
    loss_id = loss_link = loss_eig = loss_min = 0.0
    viol = {}
    for eq in m.eqs:
        l1 = float(np.sum(np.abs(r[eq["off"]:eq["off"] + eq["n"]])))
        if eq["kind"] == "triple":
            loss_id += m.counts[eq["tr"]] * l1
        elif eq["kind"] == "link":
            loss_link += m.pairs(*eq["edge"]) * l1
    for tr in m.triples:
        for bl in m.tinfo[tr]["blocks"]:
            lam = float(eig_gram[bl["name"]][0])
            if lam < 0:
                gmax = 2.0 if bl["kind"][:2] in ("lo", "hi") else 1.0
                loss_eig += m.counts[tr] * (-lam) * gmax * len(bl["E"])
    for a in range(m.C):
        for k in range(m.d + 1):
            blk = m.Fblk[a][k]
            if blk is None:
                continue
            lam = float(eig_gram[blk["name"]][0])
            if lam < 0:
                w2 = sum((m.N ** 2 if bb == "g" else m.sizes[bb] ** 2) for bb, i in blk["feats"])
                loss_eig += (-lam) * m.sizes[a] * w2 * (1 if k == 0 else 2)
    for (a, b) in m.edges:
        lo, hi = m.bounds[(a, b)]
        fine = np.linspace(lo, hi, 20001)
        hv = m.uni(f"H_{a}_{b}", (a, b), fine, vfree)
        v = float(np.max(hv - coulomb(fine)))
        viol[f"{a},{b}"] = v
        loss_min += m.pairs(a, b) * max(v, 0.0)
    rec = dict(primal_obj=pobj, dual_obj=dobj, gap=pobj - dobj,
               identity_residual_max=float(np.max(np.abs(r))), moment_eq_residual_max=sol["res_moment_eq"],
               min_eig_gram=float(min(e[0] for e in eig_gram.values())), min_eig_moment=float(min(e[0] for e in eig_mom.values())),
               min_mu=float(mu.min()) if len(mu) else None, min_slack=float(sol["slack"].min()) if len(mu) else None,
               lagrangian=dobj - float(y @ r),
               loss_identity=loss_id, loss_link=loss_link, loss_eig=loss_eig, loss_minorant=loss_min,
               bound_safe=dobj - loss_id - loss_link - loss_eig - loss_min, violation_max=max(viol.values()))
    return rec, mats, moms, eig_gram, eig_mom


def run(path, threads=1, tol=1e-10, max_iter=200, method="auto", verbose=False, settings=(), grid=200, save=None, cfg=None):
    cfg = cfg or json.load(open(path))
    N = int(cfg["N"])
    t0 = time.time()
    m = Model(cfg, grid=grid)
    t_build = time.time() - t0
    sol = solve(m, threads, tol, max_iter, method, verbose, settings)
    ev, mats, moms, eig_gram, eig_mom = evaluate(m, sol)
    es = ESTAR.get(N, float("nan"))
    orders = sorted((blk["n"] for blk in m.psd), reverse=True)
    stat = sol["status"]
    if stat in ("Solved", "AlmostSolved"):
        stat = f"Solved@{sol['tol']:.0e}" if stat == "Solved" else f"Solved@{sol['tol_reduced']:.0e}"
    sol["status"] = stat
    rec = {"kind": "n11-typed-bound-v2", "name": cfg.get("name", os.path.basename(path or "")), "N": N, "D": m.D, "minorant": m.minorant,
           "class_sizes": m.sizes, "pair_bounds": cfg["pair_bounds"], "box_products": m.box_products,
           "extra_cuts": cfg.get("extra_cuts", {}), "delta": cfg.get("delta"), "status": sol["status"], "iterations": sol["iterations"],
           "bound": ev["dual_obj"], "minus_estar": ev["dual_obj"] - es, "bound_safe_minus_estar": ev["bound_safe"] - es,
           "primal_minus_estar": ev["primal_obj"] - es, "estar": es, **ev,
           "r_prim": sol["r_prim"], "r_dual": sol["r_dual"], "build_s": round(t_build, 2), "solve_s": round(sol["solve_s"], 2),
           "equations": m.neq, "free_variables": m.nfree, "psd_scalar": m.npsd, "grid_points": m.ngrid,
           "psd_blocks": len(m.psd), "psd_orders": orders[:8], "sum_tri_sq": int(sum((n * (n + 1) // 2) ** 2 for n in orders)),
           "triple_types": len(m.triples), "pair_types": len(m.edges), "A_nnz": sol["A_nnz"], "kkt_n": sol["kkt_n"],
           "threads": threads, "tolerance": tol, "method": method, "settings": list(settings),
           "maxrss_mb": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
           "solver": "clarabel " + __import__("clarabel").__version__, "form": "moments; box Chebyshev bases; reduced root blocks; minorant " + m.minorant,
           "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if save:
        np.savez_compressed(save, y=sol["y"], mu=sol["mu"], vfree=sol["vfree"], vpsd=sol["vpsd"], mom=sol["mom"], slack=sol["slack"])
    return rec, m, sol


# ---------------------------------------------------------------------------------------------- tests
def selftest(seed=0):
    """(1) The coefficient rows agree with a direct evaluation of the identities at random points.
    (2) The energy identity of the typed bound for a random configuration and random values of all
    variables, with the rooted sums computed from the geometry (tangent planes)."""
    rng = np.random.default_rng(seed)
    sizes = [1, 2, 4]
    C = len(sizes)
    pb = {}
    for a, b in itertools.combinations_with_replacement(range(C), 2):
        lo = rng.uniform(-0.9, 0.5); hi = lo + rng.uniform(0.05, 0.4)
        pb[f"{a},{b}"] = [str(F(lo).limit_denominator(1000)), str(F(hi).limit_denominator(1000))]
    cfg = {"N": 7, "D": 6, "class_sizes": sizes, "box_products": bool(seed % 2), "pair_bounds": pb, "minorant": ("sos", "grid")[seed // 2 % 2],
           "extra_cuts": {"1,1,2": [{"0,1,0": "1", "1,0,0": "-1"}]}}
    m = Model(cfg, grid=20)
    vpsd, vfree = rng.standard_normal(m.npsd), rng.standard_normal(m.nfree)
    mats = m.mats(vpsd)
    r = m.BP @ vpsd + m.BF @ vfree
    err1 = 0.0
    for e in m.edges:
        if m.minorant == "sos":
            eq = m.eq_by[f"M_{e[0]}_{e[1]}"]
            sv = rng.uniform(*eq["sbox"], 7)
            err1 = max(err1, float(np.max(np.abs(m.minor(e, vfree, mats, sv) - m.coef_eval(eq["name"], r, sv)))))
    for tr in m.triples:
        J = m.tinfo[tr]["J"]
        pts = [rng.uniform(lo, hi, 7) for lo, hi in J]
        direct = m.sos(tr, mats, *pts) - m.lhs(tr, vfree, mats, *pts)
        err1 = max(err1, float(np.max(np.abs(direct - m.coef_eval("T_" + "_".join(map(str, tr)), r, pts)))))
    for e in m.edges:
        w = rng.uniform(*m.bounds[e], 7)
        err1 = max(err1, float(np.max(np.abs(m.link(e, vfree, mats, w) - m.coef_eval(f"L_{e[0]}_{e[1]}", r, w)))))
    # energy identity
    N = m.N
    X = rng.standard_normal((N, 3)); X /= np.linalg.norm(X, axis=1)[:, None]
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    Gm = X @ X.T
    lhs = 0.0
    for tri in itertools.combinations(range(N), 3):
        i, j, k = sorted(tri, key=lambda q: cls[q])
        tr = (cls[i], cls[j], cls[k])
        lhs += float(m.lhs(tr, vfree, mats, np.array([Gm[i, j]]), np.array([Gm[i, k]]), np.array([Gm[j, k]]))[0])
    EH = 0.0
    for i, j in itertools.combinations(range(N), 2):
        e = tuple(sorted((cls[i], cls[j])))
        lhs -= float(m.link(e, vfree, mats, np.array([Gm[i, j]]))[0])
        EH += float(m.uni(f"H_{e[0]}_{e[1]}", e, np.array([Gm[i, j]]), vfree)[0])
    rooted = 0.0
    for x in range(N):
        a = cls[x]
        e1 = np.cross(X[x], [1.0, 0.3, -0.2]); e1 /= np.linalg.norm(e1)
        e2 = np.cross(X[x], e1)
        for k in range(m.d + 1):
            blk = m.Fblk[a][k]
            if blk is None:
                continue
            w = np.zeros(blk["n"], complex)
            if k == 0:
                w[0] += 1.0                                         # the root itself: the feature g
            for y in range(N):
                if y != x:
                    zeta = (X[y] @ e1 + 1j * (X[y] @ e2)) ** k
                    # phi contains the polynomial part; zeta^k = (1 - u^2)^(k/2) e^(ik theta)
                    w += m.phi(a, cls[y], k, np.array([Gm[x, y]]))[0] * zeta
            Fm = mats[blk["name"]]
            rooted += float(w.real @ Fm @ w.real + w.imag @ Fm @ w.imag)
    rhs = EH - rooted - m.bound(vfree, vpsd)
    return err1, lhs, rhs


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("config")
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--tol", type=float, default=1e-10)
    ap.add_argument("--max-iter", type=int, default=200)
    ap.add_argument("--method", default="auto")
    ap.add_argument("--grid", type=int, default=200)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--save", default=None)
    ap.add_argument("--set", action="append", default=[], help="a setting of Clarabel, KEY=VALUE")
    ap.add_argument("--over", action="append", default=[], help="override a key of the configuration, KEY=JSON")
    a = ap.parse_args()
    if a.config == "selftest":
        for seed in range(4):
            e1, l, r = selftest(seed)
            print(f"selftest {seed}: rows vs direct evaluation {e1:.2e}; energy identity {l:.10f} = {r:.10f}, difference {l - r:.2e}")
        sys.exit(0)
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    rec, m, sol = run(a.config, a.threads, a.tol, a.max_iter, a.method, a.verbose, a.set, a.grid, a.save, cfg=cfg)
    print(json.dumps(rec, indent=1))
    print(f"{rec['name']}: D={rec['D']} classes {rec['class_sizes']} [{rec['status']}, {rec['iterations']} it, build {rec['build_s']} s, "
          f"solve {rec['solve_s']} s, {rec['maxrss_mb']:.0f} MB] bound-E* {rec['minus_estar']:+.3e} safe {rec['bound_safe_minus_estar']:+.3e} "
          f"primal {rec['primal_minus_estar']:+.3e} gap {rec['gap']:.1e} idres {rec['identity_residual_max']:.1e} "
          f"(eq {rec['equations']}, psd {rec['psd_scalar']}, orders {rec['psd_orders'][:3]})", file=sys.stderr)
