"""Numerical experiment (not a certificate): the typed three-point bound of `N11/numerics/tb2.py`, extended by
terms that hold for minimizers only and by terms that the cells of this study need.

    python tbx.py CONFIG.json [--solver clarabel|sdpa] [--save OUT.npz] > record.json
    python tbx.py selftest

The model of tb2.py is unchanged (classes, an interval for every pair type, rooted kernels of the circle, shares,
one identity for every triple type, H_ab <= f exactly). New keys of the configuration, all optional:

  "stat": {"deg": m, "kscale": 1}
                                stationarity.  For a stationary configuration and all i != k
                                    S_ik = sum_{j != i} [ (t_ik - t_jk) q3(t_ij) - (1/2) t_ik q1(t_ij) ] = 0,
                                q1(u) = (2 - 2u)^(-1/2), q3(u) = (2 - 2u)^(-3/2).  The bound is a bound for
                                    E + sum_{i != k} m_ik(t_ik) S_ik
                                with a polynomial m_ab of degree m for every ordered pair of classes.  q1 and q3 are
                                replaced by their Chebyshev interpolants on the interval of the pair type, of the
                                largest degree that the degree D of the identities admits.  Every coefficient of a
                                multiplier is a difference of two nonnegative unknowns, and the objective is charged
                                kscale * sup |S_hat_ik - S_ik| for each: with kscale = 1 the value is a bound for
                                the stationary configurations of the cell in spite of the interpolants.
  "ubar": U                     the potential of every point is at most U:  E >= E - sum_a mu_a sum_{i in a} (U - U_i),
                                mu_a >= 0.  The condition on the pair polynomial becomes K_ab <= (1 + mu_a + mu_b) f.
  "lin_cuts": [{"c0": c, "coef": {"a,b": c_ab}}]
                                linear inequalities  c + sum_{pairs} c_ab t_ij >= 0  that hold on the cell; each gets a
                                multiplier nu >= 0.
  "pair_extra": {"a,b": [p0, p1, ...]}
                                a polynomial (monomial coefficients in t) that is added to the potential of a pair type:
                                the bound is a bound for  sum_pairs (f + p_ab)(t_ij).
  "stab": {"deg": 0}            second variation of one point in the direction of another point (see `_extend`).

Everything is linear in the new unknowns, so that they are new columns of the program of tb2.py.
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

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

import tb2
from tb2 import box_coord, cheb, coulomb

S2 = np.sqrt(2.0)


def q1(u):
    return (2.0 - 2.0 * np.asarray(u, float)) ** -0.5


def q3(u):
    return (2.0 - 2.0 * np.asarray(u, float)) ** -1.5


def q5(u):
    return (2.0 - 2.0 * np.asarray(u, float)) ** -2.5


def cheb_interp(fun, lo, hi, n):
    """Chebyshev coefficients (in the box coordinate) of the interpolant of degree n of `fun` on [lo, hi], and the
    largest error on a fine grid."""
    M = n + 1
    x = np.cos((np.arange(M) + 0.5) * np.pi / M)
    w = (lo + hi) / 2 + (hi - lo) / 2 * x
    T = cheb(n, x) * (np.where(np.arange(n + 1) == 0, 1.0, 2.0) / M)[:, None]
    c = T @ fun(w)
    fine = np.cos(np.linspace(0, np.pi, 4001))
    err = float(np.max(np.abs(cheb(n, fine).T @ c - fun((lo + hi) / 2 + (hi - lo) / 2 * fine))))
    return c, err


def cheval(c, x):
    return cheb(len(c) - 1, x).T @ c


# roles of a triple of points p1, p2, p3 with (u, v, t) = (t_12, t_13, t_23):
# (variable of t_ik, variable of t_ij, variable of t_jk, position of i, position of k)
ROLES = ((0, 1, 2, 0, 1), (0, 2, 1, 1, 0), (1, 0, 2, 0, 2), (1, 2, 0, 2, 0), (2, 0, 1, 1, 2), (2, 1, 0, 2, 1))


class ModelX(tb2.Model):
    def __init__(self, cfg, grid=200):
        super().__init__(cfg, grid)
        self._extend()

    # ---------------------------------------------------------------- new columns
    def _extend(self):
        cfg, D = self.cfg, self.D
        nf0, np0 = self.nfree, self.npsd
        self.nfree_old, self.npsd_old = nf0, np0
        accf, accp = ([], [], []), ([], [], [])
        newfree, newpsd, objf, objp = [], [], {}, {}
        rhs = self.rhs.copy()
        self.xinfo = dict(stat=None, ubar=None, cuts=[], extra={}, stab=None)

        def free_block(name, size):
            off = self.nfree
            self.free[name] = (off, size)
            self.nfree += size
            return off

        def nonneg(name, **meta):
            blk = dict(name=name, n=1, off=self.npsd, kind="scalar", **meta)
            self.psd.append(blk)
            self.psd_by[name] = blk
            self.npsd += 1
            return blk["off"]

        opairs = [(a, b) for a in range(self.C) for b in range(self.C) if a != b or self.sizes[a] >= 2]
        edge = lambda a, b: (a, b) if a <= b else (b, a)

        # ---- fixed polynomial added to the potential of a pair type:  link - extra = 0
        for key, pol in cfg.get("pair_extra", {}).items():
            a, b = sorted(map(int, key.split(",")))
            lo, hi = self.bounds[(a, b)]
            w = (lo + hi) / 2 + (hi - lo) / 2 * self.xs
            pol = [float(F(str(c))) if not isinstance(c, (int, float)) else float(c) for c in pol]
            assert len(pol) - 1 <= D
            vals = sum(c * w ** k for k, c in enumerate(pol))
            off = self.eq_by[f"L_{a}_{b}"]["off"]
            rhs[off:off + D + 1] += self.P1 @ vals
            self.xinfo["extra"][(a, b)] = pol

        # ---- stationarity
        # Every coefficient of a multiplier is a difference of two nonnegative numbers, and the objective is charged
        # kscale * kappa_ab for each of them, where kappa_ab >= sup |S_hat_ik - S_ik| on the cell (i in a, k in b):
        # with kscale = 1 the value of the program is a bound for the stationary configurations of the cell although
        # q1 and q3 are replaced by interpolants.
        st = cfg.get("stat")
        if st is not None:
            dm = int(st.get("deg", 0))
            ks = float(st.get("kscale", 1.0))
            nq = D - 1 - dm
            assert nq >= 1
            app = {}
            for (a, b) in self.edges:
                lo, hi = self.bounds[(a, b)]
                c3, e3 = cheb_interp(q3, lo, hi, nq)
                c1, e1 = cheb_interp(q1, lo, hi, nq)
                app[(a, b)] = dict(c3=c3, c1=c1, e3=e3, e1=e1)
            kappa, cols = {}, {}
            for (a, b) in opairs:
                Jy = self.bounds[edge(a, b)]
                kap = 0.5 * (1 + Jy[1]) * app[edge(a, b)]["e1"]
                for c in range(self.C):
                    nc = self.sizes[c] - (c == a) - (c == b)
                    if nc <= 0:
                        continue
                    Jz = self.bounds[edge(c, b)]
                    ap = app[edge(a, c)]
                    dyz = max(abs(Jy[1] - Jz[0]), abs(Jz[1] - Jy[0]))
                    kap += nc * (dyz * ap["e3"] + 0.5 * max(abs(Jy[0]), abs(Jy[1])) * ap["e1"])
                kappa[(a, b)] = kap
                npo = self.sizes[a] * self.sizes[b] if a != b else self.sizes[a] * (self.sizes[a] - 1)
                cp, cn = [], []
                for n in range(dm + 1):
                    cp.append(nonneg(f"mp_{a}_{b}_{n}", role="stat", pair=(a, b)))
                    cn.append(nonneg(f"mn_{a}_{b}_{n}", role="stat", pair=(a, b)))
                    objp[cp[-1]] = objp[cn[-1]] = -ks * kap * npo
                cols[(a, b)] = (cp, cn)
            # pair part:  (m_ab + m_ba)(w) Psi(w),  Psi(w) = -(1/2)(1 + w) q1(w)
            for (a, b) in self.edges:
                lo, hi = self.bounds[(a, b)]
                w = (lo + hi) / 2 + (hi - lo) / 2 * self.xs
                psi = -0.5 * (1 + w) * cheval(app[(a, b)]["c1"], self.xs)
                Tn = cheb(dm, self.xs)
                off = self.eq_by[f"L_{a}_{b}"]["off"]
                for n in range(dm + 1):
                    cf = self.P1 @ (Tn[n] * psi)
                    for (x, y) in ((a, b), (b, a)):
                        self._add(accp, off + np.arange(D + 1), cols[(x, y)][0][n], -cf)
                        self._add(accp, off + np.arange(D + 1), cols[(x, y)][1][n], +cf)
            # triple part
            for tr in self.triples:
                J = self.tinfo[tr]["J"]
                off = self.eq_by["T_" + "_".join(map(str, tr))]["off"]
                W = [(lo + hi) / 2 + (hi - lo) / 2 * x for x, (lo, hi) in zip(self.X3, J)]
                ed = [edge(tr[0], tr[1]), edge(tr[0], tr[2]), edge(tr[1], tr[2])]
                for (vy, vx, vz, pi, pk) in ROLES:
                    ap = app[ed[vx]]
                    phi = (W[vy] - W[vz]) * cheval(ap["c3"], self.X3[vx]) - 0.5 * W[vy] * cheval(ap["c1"], self.X3[vx])
                    Tn = cheb(dm, self.X3[vy])
                    cp, cn = cols[(tr[pi], tr[pk])]
                    for n in range(dm + 1):
                        cf = self.P3 @ (Tn[n] * phi)
                        nz = np.nonzero(np.abs(cf) > 1e-15)[0]
                        self._add(accp, off + nz, cp[n], -cf[nz])
                        self._add(accp, off + nz, cn[n], +cf[nz])
            self.xinfo["stat"] = dict(deg=dm, nq=nq, cols=cols, app=app, kappa=kappa, kscale=ks)

        # ---- second variation of the point i in the direction of the point k (times 1 - t_ik^2):
        #   T_ik = sum_{j != i} [ 3 (t_jk - t_ij t_ik)^2 q5(t_ij) - (1 - t_ik^2) q3(t_ij) + (1/2)(1 - t_ik^2) q1(t_ij) ] >= 0,
        # with a constant multiplier nu_ab >= 0 for every ordered pair of classes:  E >= E - sum nu T.
        sb = cfg.get("stab")
        if sb is not None:
            nq5 = D - 4
            nq3 = D - 2
            assert nq5 >= 0
            colsb = {p: nonneg(f"sb_{p[0]}_{p[1]}", role="stab", pair=p) for p in opairs}
            ksb = float(sb.get("kscale", 1.0))
            app = {}
            for (a, b) in self.edges:
                lo, hi = self.bounds[(a, b)]
                c5, e5 = cheb_interp(q5, lo, hi, nq5)
                c3, e3 = cheb_interp(q3, lo, hi, nq3)
                c1, e1 = cheb_interp(q1, lo, hi, nq3)
                c1h, e1h = cheb_interp(q1, lo, hi, D - 2)
                app[(a, b)] = dict(c5=c5, c3=c3, c1=c1, e5=e5, e3=e3, e1=e1, e1h=e1h)
            for (a, b) in opairs:                           # charge sup |T_hat - T| to the objective
                Jy = self.bounds[edge(a, b)]
                y2 = 1.0 - (0.0 if Jy[0] <= 0.0 <= Jy[1] else min(Jy[0] ** 2, Jy[1] ** 2))
                kap = (0.75 * (1 + Jy[1]) ** 2 + 0.5 * (1 + Jy[1]) + 0.5 * y2) * app[edge(a, b)]["e1h"]
                for c in range(self.C):
                    nc = self.sizes[c] - (c == a) - (c == b)
                    if nc <= 0:
                        continue
                    Jx, Jz = self.bounds[edge(a, c)], self.bounds[edge(c, b)]
                    ap = app[edge(a, c)]
                    xy = [x * y for x in Jx for y in Jy]
                    zm = max(abs(Jz[1] - min(xy)), abs(Jz[0] - max(xy)))
                    kap += nc * (3 * zm * zm * ap["e5"] + y2 * ap["e3"] + 0.5 * y2 * ap["e1"])
                npo = self.sizes[a] * self.sizes[b] if a != b else self.sizes[a] * (self.sizes[a] - 1)
                objp[colsb[(a, b)]] = -ksb * kap * npo
            for (a, b) in self.edges:                       # the term j = k:  3 (1 - w^2)^2 q5 - (1 - w^2) q3 + (1 - w^2) q1 / 2
                lo, hi = self.bounds[(a, b)]
                w = (lo + hi) / 2 + (hi - lo) / 2 * self.xs
                # (1 - w^2)^2 q5(w) = (1 + w)^2 q1(w) / 4,  (1 - w^2) q3(w) = (1 + w) q1(w) / 2: use q1 only (degree <= D)
                c1h, _ = cheb_interp(q1, lo, hi, D - 2)
                qv = cheval(c1h, self.xs)
                val = 0.75 * (1 + w) ** 2 * qv - 0.5 * (1 + w) * qv + 0.5 * (1 - w * w) * qv
                off = self.eq_by[f"L_{a}_{b}"]["off"]
                cf = self.P1 @ val
                for (x, y) in ((a, b), (b, a)):
                    self._add(accp, off + np.arange(D + 1), colsb[(x, y)], +cf)       # extra = -nu T: link + nu T = 0
            for tr in self.triples:
                J = self.tinfo[tr]["J"]
                off = self.eq_by["T_" + "_".join(map(str, tr))]["off"]
                W = [(lo + hi) / 2 + (hi - lo) / 2 * x for x, (lo, hi) in zip(self.X3, J)]
                ed = [edge(tr[0], tr[1]), edge(tr[0], tr[2]), edge(tr[1], tr[2])]
                for (vy, vx, vz, pi, pk) in ROLES:
                    ap = app[ed[vx]]
                    y, x, z = W[vy], W[vx], W[vz]
                    th = (3 * (z - x * y) ** 2 * cheval(ap["c5"], self.X3[vx]) - (1 - y * y) * cheval(ap["c3"], self.X3[vx])
                          + 0.5 * (1 - y * y) * cheval(ap["c1"], self.X3[vx]))
                    cf = self.P3 @ th
                    nz = np.nonzero(np.abs(cf) > 1e-15)[0]
                    self._add(accp, off + nz, colsb[(tr[pi], tr[pk])], +cf[nz])       # Xi = -nu Theta
            self.xinfo["stab"] = dict(cols=colsb, app=app)

        # ---- potential of a point at most ubar
        if cfg.get("ubar") is not None:
            ub = float(cfg["ubar"])
            mu = {}
            for a in range(self.C):
                mu[a] = nonneg(f"mu_{a}", role="mu", cls=a)
                objp[mu[a]] = -ub * self.sizes[a]
            for (a, b) in self.edges:
                off = self.eq_by[f"M_{a}_{b}"]["off"]
                for x in (a, b):
                    self._add(accp, off, mu[x], -1.0)
            self.xinfo["ubar"] = dict(ubar=ub, cols=mu)

        # ---- linear cuts
        for q, cut in enumerate(cfg.get("lin_cuts", [])):
            col = nonneg(f"nu_{q}", role="cut", index=q)
            c0 = float(cut.get("c0", 0.0))
            objp[col] = -c0
            coef = {}
            for key, c in cut["coef"].items():
                a, b = sorted(map(int, key.split(",")))
                coef[(a, b)] = float(c)
                lo, hi = self.bounds[(a, b)]
                off = self.eq_by[f"L_{a}_{b}"]["off"]
                self._add(accp, off + 0, col, float(c) * (lo + hi) / 2)
                self._add(accp, off + 1, col, float(c) * (hi - lo) / 2)
            self.xinfo["cuts"].append(dict(c0=c0, coef=coef, col=col))

        # ---- assemble
        def cat(acc, shape):
            if not acc[0]:
                return sp.csr_matrix(shape)
            return sp.csr_matrix((np.concatenate(acc[2]), (np.concatenate(acc[0]), np.concatenate(acc[1]))), shape=shape)
        nfn, npn = self.nfree - nf0, self.npsd - np0
        if nfn:
            Bn = cat((accf[0], [c - nf0 for c in accf[1]], accf[2]), (self.neq, nfn))
            self.BF = sp.hstack([self.BF, Bn], format="csr")
            self.cfree = np.concatenate([self.cfree, np.zeros(nfn)])
        if npn:
            Bn = cat((accp[0], [np.asarray(c) - np0 for c in accp[1]], accp[2]), (self.neq, npn))
            self.BP = sp.hstack([self.BP, Bn], format="csr")
            cp = np.zeros(npn)
            for k, v in objp.items():
                cp[k - np0] = v
            self.cpsd = np.concatenate([self.cpsd, cp])
        self.rhs = rhs
        self.E = sp.csr_matrix((0, self.nfree))

    # ---------------------------------------------------------------- direct evaluation of the new terms
    def mcoef(self, vpsd, a, b):
        cp, cn = self.xinfo["stat"]["cols"][(a, b)]
        return np.array([vpsd[p] - vpsd[n] for p, n in zip(cp, cn)])

    def mval(self, vpsd, a, b, w):
        e = (a, b) if a <= b else (b, a)
        return cheval(self.mcoef(vpsd, a, b), box_coord(self.bounds[e], w))

    def lagrange_terms(self, X, cls, vfree, vpsd, exact=False):
        """The value of all new terms at a configuration: sum m S (with the interpolants, or with q1, q3 exactly),
        - sum mu (U - U_i), - sum nu (cut), sum p_ab, - sum nu_stab T."""
        N = len(X)
        G = X @ X.T
        out = dict(stat=0.0, ubar=0.0, cuts=0.0, extra=0.0, stab=0.0)
        edge = lambda a, b: (a, b) if a <= b else (b, a)
        st = self.xinfo["stat"]
        if st is not None:
            for i in range(N):
                for k in range(N):
                    if i == k:
                        continue
                    y = G[i, k]
                    s = 0.0
                    for j in range(N):
                        if j == i:
                            continue
                        e = edge(cls[i], cls[j])
                        x = G[i, j]
                        if exact:
                            a3, a1 = q3(x), q1(x)
                        else:
                            xb = box_coord(self.bounds[e], np.array([x]))
                            a3, a1 = cheval(st["app"][e]["c3"], xb)[0], cheval(st["app"][e]["c1"], xb)[0]
                        if j == k:
                            s += -0.5 * (1 + y) * a1
                        else:
                            s += (y - G[j, k]) * a3 - 0.5 * y * a1
                    out["stat"] += float(self.mval(vpsd, cls[i], cls[k], np.array([y]))[0]) * s
        ub = self.xinfo["ubar"]
        if ub is not None:
            for i in range(N):
                Ui = sum(coulomb(G[i, j]) for j in range(N) if j != i)
                out["ubar"] -= vpsd[ub["cols"][cls[i]]] * (ub["ubar"] - Ui)
        for cut in self.xinfo["cuts"]:
            gv = cut["c0"] + sum(cut["coef"].get(edge(cls[i], cls[j]), 0.0) * G[i, j] for i in range(N) for j in range(i + 1, N))
            out["cuts"] -= vpsd[cut["col"]] * gv
            out["cuts_const"] = out.get("cuts_const", 0.0) - vpsd[cut["col"]] * cut["c0"]
        for i in range(N):
            for j in range(i + 1, N):
                pol = self.xinfo["extra"].get(edge(cls[i], cls[j]))
                if pol is not None:
                    out["extra"] += sum(c * G[i, j] ** k for k, c in enumerate(pol))
        sb = self.xinfo["stab"]
        if sb is not None:
            for i in range(N):
                for k in range(N):
                    if i == k:
                        continue
                    y = G[i, k]
                    s = 0.0
                    for j in range(N):
                        if j == i:
                            continue
                        e = edge(cls[i], cls[j])
                        x = G[i, j]
                        if j == k:
                            if exact:
                                qv = q1(x)
                            else:
                                c1h, _ = cheb_interp(q1, *self.bounds[e], self.D - 2)
                                qv = cheval(c1h, box_coord(self.bounds[e], np.array([x])))[0]
                            s += 0.75 * (1 + x) ** 2 * qv - 0.5 * (1 + x) * qv + 0.5 * (1 - x * x) * qv
                            continue
                        if exact:
                            a5, a3, a1 = q5(x), q3(x), q1(x)
                        else:
                            xb = box_coord(self.bounds[e], np.array([x]))
                            ap = sb["app"][e]
                            a5, a3, a1 = cheval(ap["c5"], xb)[0], cheval(ap["c3"], xb)[0], cheval(ap["c1"], xb)[0]
                        s += 3 * (G[j, k] - x * y) ** 2 * a5 - (1 - y * y) * a3 + 0.5 * (1 - y * y) * a1
                    out["stab"] -= vpsd[sb["cols"][(cls[i], cls[k])]] * s
        return out

    def stat_penalty(self, vpsd):
        """The amount that the objective is charged for the interpolants (stationarity and second variation)."""
        tot = 0.0
        for blk in self.psd:
            if blk.get("role") in ("stat", "stab"):
                tot -= self.cpsd[blk["off"]] * vpsd[blk["off"]]
        return float(tot)


def evaluate(m, sol):
    """Values, residuals and the corrected ("safe") bound of a solution of the extended program."""
    vfree, vpsd, y = sol["vfree"], sol["vpsd"], sol["y"]
    dobj = m.bound(vfree, vpsd)
    r = m.BP @ vpsd + m.BF @ vfree - m.rhs
    mats = m.mats(vpsd)
    eig = {n: np.linalg.eigvalsh(M_) for n, M_ in mats.items()}
    loss_id = loss_link = loss_eig = loss_min = loss_minres = 0.0
    for eq in m.eqs:
        l1 = float(np.sum(np.abs(r[eq["off"]:eq["off"] + eq["n"]])))
        if eq["kind"] == "triple":
            loss_id += m.counts[eq["tr"]] * l1
        elif eq["kind"] == "link":
            loss_link += m.pairs(*eq["edge"]) * l1
        elif eq["kind"] == "minor":
            loss_minres = max(loss_minres, l1)
    for tr in m.triples:
        for bl in m.tinfo[tr]["blocks"]:
            lam = float(eig[bl["name"]][0])
            if lam < 0:
                gmax = 2.0 if bl["kind"][:2] in ("lo", "hi") else 1.0
                loss_eig += m.counts[tr] * (-lam) * gmax * len(bl["E"])
    for a in range(m.C):
        for k in range(m.d + 1):
            blk = m.Fblk[a][k]
            if blk is None:
                continue
            lam = float(eig[blk["name"]][0])
            if lam < 0:
                w2 = sum((m.N ** 2 if bb == "g" else m.sizes[bb] ** 2) for bb, i in blk["feats"])
                loss_eig += (-lam) * m.sizes[a] * w2 * (1 if k == 0 else 2)
    ub = m.xinfo["ubar"]
    scal_neg = 0.0
    for blk in m.psd:
        if blk.get("kind") == "scalar":
            scal_neg = min(scal_neg, float(vpsd[blk["off"]]))
    viol = {}
    for (a, b) in m.edges:
        lo, hi = m.bounds[(a, b)]
        fine = np.linspace(lo, hi, 20001)
        hv = m.uni(f"H_{a}_{b}", (a, b), fine, vfree)
        fac = 1.0
        if ub is not None:
            fac += max(vpsd[ub["cols"][a]], 0.0) + max(vpsd[ub["cols"][b]], 0.0)
        v = float(np.max(hv - fac * coulomb(fine)))
        viol[f"{a},{b}"] = v
        loss_min += m.pairs(a, b) * max(v, 0.0)
    loss_stat = 0.0 if m.xinfo['stat'] is None else (1.0 - m.xinfo['stat']['kscale']) * m.stat_penalty(vpsd) / max(m.xinfo['stat']['kscale'], 1e-300) if 0 < m.xinfo['stat']['kscale'] < 1 else 0.0
    msup = None
    if m.xinfo["stat"] is not None:
        msup = float(max(np.sum(np.abs(m.mcoef(vpsd, a, b))) for (a, b) in m.xinfo["stat"]["cols"]))
    rec = dict(dual_obj=dobj, identity_residual_max=float(np.max(np.abs(r))),
               min_eig_gram=float(min(e[0] for e in eig.values())), min_scalar=scal_neg,
               loss_identity=loss_id, loss_link=loss_link, loss_eig=loss_eig, loss_minorant=loss_min, loss_stat=loss_stat,
               minor_residual_l1_max=loss_minres, multiplier_sup=msup, stat_penalty=m.stat_penalty(vpsd),
               bound_safe=dobj - loss_id - loss_link - loss_eig - loss_min - loss_stat, violation_max=max(viol.values()))
    if "y" in sol and sol["y"] is not None and len(sol["y"]) == m.neq:
        rec["lagrangian"] = dobj - float(y @ r)
    return rec, mats, eig


# ---------------------------------------------------------------------------------------------- solvers
def solve_clarabel(m, threads=1, tol=1e-9, max_iter=200, verbose=False):
    sol = tb2.solve(m, threads, tol, max_iter, "auto", verbose, ())
    return sol


def eliminate(m):
    """Elimination of the pair polynomials, shares and constants of tb2.py (as in tb2_sdpa.py); the free variables
    of the extension stay and are split into differences of nonnegative variables."""
    D = m.D
    nf0 = m.nfree_old
    BF, BP = m.BF.tocsr(), m.BP.tocsr()
    BF0, BF1 = BF[:, :nf0], BF[:, nf0:]
    piv = []
    for tr in m.triples:
        piv.append(m.eq_by["T_" + "_".join(map(str, tr))]["off"] + m.rowid[0, 0, 0])
    for (a, b) in m.edges:
        for c, mc in m.avail(a, b):
            tr = tuple(sorted((a, b, c)))
            eq = m.eq_by["T_" + "_".join(map(str, tr))]
            x, y, z = tr
            var = [(x, y, z), (x, z, y), (y, z, x)].index((a, b, c))
            for j in range(1, D + 1):
                e = [0, 0, 0]; e[var] = j
                piv.append(eq["off"] + m.rowid[tuple(e)])
        piv += list(m.eq_by[f"L_{a}_{b}"]["off"] + np.arange(D + 1))
        piv.append(m.eq_by[f"M_{a}_{b}"]["off"])
    piv = np.array(sorted(piv))
    assert len(set(piv)) == nf0 == len(piv)
    rest = np.setdiff1d(np.arange(m.neq), piv)
    lu = spla.splu(BF0[piv].tocsc())
    BFr = BF0[rest]
    nzr = np.unique(BFr.nonzero()[0])
    Yd = lu.solve(BFr[nzr].T.toarray(), trans="T").T
    Yd[np.abs(Yd) < 1e-14] = 0.0
    rr, cc = np.nonzero(Yd)
    Y = sp.csr_matrix((Yd[rr, cc], (nzr[rr], cc)), shape=(len(rest), nf0))
    BPp, BF1p = BP[piv], BF1[piv]
    Ared = (BP[rest] - Y @ BPp).tocsr()
    Zred = (BF1[rest] - Y @ BF1p).tocsr()
    rhs = m.rhs[rest] - Y @ m.rhs[piv]
    w = lu.solve(m.cfree[:nf0], trans="T")
    cred = m.cpsd - BPp.T @ w
    cz = m.cfree[nf0:] - BF1p.T @ w
    return dict(piv=piv, rest=rest, lu=lu, Y=Y, BPp=BPp, BF1p=BF1p, Ared=Ared, Zred=Zred, rhs=rhs, cred=cred, cz=cz,
                const=float(w @ m.rhs[piv]), w=w)


def svec_to_full(m):
    """Map from the full matrices (LP entries first) to the scaled triangles; scalar blocks go to the LP part."""
    rows, cols, vals = [], [], []
    scal = [blk for blk in m.psd if blk["n"] == 1 and blk.get("kind") == "scalar"]
    mat = [blk for blk in m.psd if not (blk["n"] == 1 and blk.get("kind") == "scalar")]
    off = 0
    for blk in scal:
        rows.append(np.array([blk["off"]])); cols.append(np.array([off])); vals.append(np.ones(1))
        off += 1
    nl = off
    for blk in mat:
        n = blk["n"]
        iu, ju = np.triu_indices(n)
        k = blk["off"] + ju * (ju + 1) // 2 + iu
        dg = iu == ju
        rows += [k[dg], k[~dg], k[~dg]]
        cols += [off + iu[dg] * n + iu[dg], off + iu[~dg] * n + ju[~dg], off + ju[~dg] * n + iu[~dg]]
        vals += [np.ones(dg.sum()), np.full((~dg).sum(), 1 / S2), np.full((~dg).sum(), 1 / S2)]
        off += n * n
    U = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m.npsd, off))
    return U, nl, mat


def solve_sdpa(m, threads=1, eps=1e-8, max_iter=200, verbose=False, params=None, zpen=0.0):
    el = eliminate(m)
    U, nl, mat = svec_to_full(m)
    nz = m.nfree - m.nfree_old
    A = (el["Ared"] @ U).tocsc()
    c = -(U.T @ el["cred"])
    if nz:                                                    # z = z+ - z-: LP variables, placed first
        Zr = el["Zred"].tocsc()
        A = sp.hstack([Zr, -Zr, A], format="csc")
        c = np.concatenate([-el["cz"] + zpen, el["cz"] + zpen, c])
    sys.path.insert(0, os.environ.get("SDPA_DIR", "/home/lukas/Lean4CAP-data/sdpa-double"))
    import sdpap
    K = sdpap.SymCone(l=int(2 * nz + nl), s=tuple(int(blk["n"]) for blk in mat))
    Jc = sdpap.SymCone(f=int(A.shape[0]))
    opt = {"print": "display" if verbose else "no", "epsilonStar": eps, "epsilonDash": eps, "maxIteration": max_iter, "numThreads": threads}
    opt.update(params or {})
    t1 = time.time()
    x, y, info, tinfo, sinfo = sdpap.solve(A, sp.csc_matrix(el["rhs"]).T, sp.csc_matrix(c).T, K, Jc, opt)
    t_solve = time.time() - t1
    x = np.asarray(x.todense()).ravel() if sp.issparse(x) else np.asarray(x).ravel()
    y = np.asarray(y.todense()).ravel() if sp.issparse(y) else np.asarray(y).ravel()
    z = x[:nz] - x[nz:2 * nz] if nz else np.zeros(0)
    vpsd = U @ x[2 * nz:]
    v0 = el["lu"].solve(m.rhs[el["piv"]] - el["BPp"] @ vpsd - (el["BF1p"] @ z if nz else 0.0))
    vfree = np.concatenate([v0, z])
    yy = np.zeros(m.neq)
    yy[el["rest"]] = -y
    yy[el["piv"]] = el["w"] - el["Y"].T @ (-y)
    return dict(status=str(info.get("phasevalue")), iterations=int(sinfo.get("iteration", -1)), solve_s=t_solve, y=yy, vfree=vfree,
                vpsd=vpsd, sdpa_primal_obj=float(info["primalObj"]), sdpa_dual_obj=float(info["dualObj"]),
                sdpa_primal_error=info.get("primalError"), sdpa_dual_error=info.get("dualError"),
                equations_after_elimination=int(A.shape[0]), zsplit_max=float(np.max(np.abs(x[:2 * nz]))) if nz else 0.0)


def run(cfg, solver="clarabel", threads=1, tol=1e-9, max_iter=200, verbose=False, save=None, params=None, zpen=0.0):
    N = int(cfg["N"])
    t0 = time.time()
    m = ModelX(cfg)
    t_build = time.time() - t0
    if solver == "clarabel":
        sol = solve_clarabel(m, threads, tol, max_iter, verbose)
        extra = dict(primal_obj=float(m.rhs @ sol["y"]), r_prim=sol["r_prim"], r_dual=sol["r_dual"],
                     solver="clarabel " + __import__("clarabel").__version__)
        if sol["status"] in ("Solved", "AlmostSolved"):
            sol["status"] = f"Solved@{sol['tol']:.0e}" if sol["status"] == "Solved" else f"Solved@{sol['tol_reduced']:.0e}"
    else:
        sol = solve_sdpa(m, threads, tol, max_iter, verbose, params, zpen)
        extra = dict(primal_obj=float(m.rhs @ sol["y"]), sdpa_primal_obj=sol["sdpa_primal_obj"], sdpa_dual_obj=sol["sdpa_dual_obj"],
                     sdpa_primal_error=sol["sdpa_primal_error"], sdpa_dual_error=sol["sdpa_dual_error"],
                     equations_after_elimination=sol["equations_after_elimination"], zsplit_max=sol["zsplit_max"],
                     solver="sdpa (sdpap), double precision")
    ev, mats, eig = evaluate(m, sol)
    es = tb2.ESTAR.get(N, float("nan"))
    ref = float(cfg.get("reference", es))
    orders = sorted((blk["n"] for blk in m.psd), reverse=True)
    rec = {"kind": "n11p-typed-bound", "name": cfg.get("name"), "N": N, "D": m.D, "class_sizes": m.sizes,
           "pair_bounds": cfg["pair_bounds"], "stat": cfg.get("stat"), "ubar": cfg.get("ubar"), "stab": cfg.get("stab"),
           "lin_cuts": len(cfg.get("lin_cuts", [])), "pair_extra": bool(cfg.get("pair_extra")), "meta": cfg.get("meta"),
           "status": sol["status"], "iterations": sol["iterations"], "bound": ev["dual_obj"], "reference": ref,
           "minus_ref": ev["dual_obj"] - ref, "safe_minus_ref": ev["bound_safe"] - ref, "primal_minus_ref": extra["primal_obj"] - ref,
           **ev, **extra, "build_s": round(t_build, 2), "solve_s": round(sol["solve_s"], 2), "equations": m.neq,
           "free_variables": m.nfree, "psd_scalar": m.npsd, "psd_blocks": len(m.psd), "psd_orders": orders[:6],
           "factor_entries": int(sum(blk["n"] ** 2 for blk in m.psd)), "threads": threads, "tolerance": tol,
           "maxrss_mb": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
           "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if save:
        np.savez_compressed(save, y=sol["y"], vfree=sol["vfree"], vpsd=sol["vpsd"])
    return rec, m, sol


# ---------------------------------------------------------------------------------------------- tests
def selftest(seed=0):
    """(1) The new columns against a direct evaluation: for random values of all unknowns and a random configuration,
           sum_pairs (H + extra) + (new terms with interpolants) - rooted - objective
             = sum_triples (SOS - residual) - sum_pairs residual      (an algebraic identity).
       (2) The meaning of the stationarity term: S_ik (exact q1, q3) = P_i x_k . grad_i E, and = 0 at a stationary point.
       (3) The second variation term against a finite difference of the energy."""
    rng = np.random.default_rng(seed)
    sizes = [1, 2, 4] if seed % 2 == 0 else [1, 1, 1, 1, 1, 1, 1]
    C = len(sizes)
    N = sum(sizes)
    X = rng.standard_normal((N, 3)); X /= np.linalg.norm(X, axis=1)[:, None]
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    Gm = X @ X.T
    pb = {}
    for a, b in itertools.combinations_with_replacement(range(C), 2):
        vals = [Gm[i, j] for i in range(N) for j in range(N) if i != j and cls[i] == a and cls[j] == b]
        if not vals:
            continue
        lo, hi = max(min(vals) - 0.07, -1.0), min(max(vals) + 0.07, 0.99)
        pb[f"{a},{b}"] = [str(F(lo).limit_denominator(1000)), str(F(hi).limit_denominator(1000))]
    cfg = {"N": N, "D": 6, "class_sizes": sizes, "pair_bounds": pb, "stat": {"deg": seed % 3}, "ubar": 5.5,
           "lin_cuts": [{"c0": 0.3, "coef": {k: float(rng.standard_normal()) for k in pb}}],
           "pair_extra": {k: [0.1, -0.2, 0.05] for k in list(pb)[:2]}, "stab": {"deg": 0}}
    m = ModelX(cfg)
    vpsd, vfree = rng.standard_normal(m.npsd), rng.standard_normal(m.nfree)
    mats = m.mats(vpsd)
    r = m.BP @ vpsd + m.BF @ vfree - m.rhs
    # left side
    EH = 0.0
    for i, j in itertools.combinations(range(N), 2):
        e = tuple(sorted((cls[i], cls[j])))
        EH += float(m.uni(f"H_{e[0]}_{e[1]}", e, np.array([Gm[i, j]]), vfree)[0])
    lt = m.lagrange_terms(X, cls, vfree, vpsd)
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
                w[0] += 1.0
            for y in range(N):
                if y != x:
                    zeta = (X[y] @ e1 + 1j * (X[y] @ e2)) ** k
                    w += m.phi(a, cls[y], k, np.array([Gm[x, y]]))[0] * zeta
            Fm = mats[blk["name"]]
            rooted += float(w.real @ Fm @ w.real + w.imag @ Fm @ w.imag)
    # the terms with mu and nu: the objective contains - ubar sum n_a mu_a - c0 nu, the potential part is in the minorant
    # equation, whose residual is not part of this identity; add  sum_i mu U_i  by hand through lagrange_terms["ubar"]
    obj_scal = sum(m.cpsd[blk["off"]] * vpsd[blk["off"]] for blk in m.psd if blk.get("kind") == "scalar")
    left = (EH + lt["stat"] + (lt["cuts"] - lt.get("cuts_const", 0.0)) + lt["extra"] + lt["stab"] - rooted
            - (m.bound(vfree, vpsd) - obj_scal))
    right = 0.0
    for tri in itertools.combinations(range(N), 3):
        i, j, k = sorted(tri, key=lambda q: cls[q])
        tr = (cls[i], cls[j], cls[k])
        pts = (np.array([Gm[i, j]]), np.array([Gm[i, k]]), np.array([Gm[j, k]]))
        right += float(m.sos(tr, mats, *pts)[0] - m.coef_eval("T_" + "_".join(map(str, tr)), r, pts)[0])
    for i, j in itertools.combinations(range(N), 2):
        e = tuple(sorted((cls[i], cls[j])))
        right -= float(m.coef_eval(f"L_{e[0]}_{e[1]}", r, np.array([Gm[i, j]]))[0])
    # (2) stationarity term against the gradient
    import geom as g
    Gt = g.tgrad(X)
    err2 = 0.0
    for i in range(N):
        for k in range(N):
            if i == k:
                continue
            y = Gm[i, k]
            s = sum((-0.5 * (1 + y) * q1(Gm[i, j])) if j == k else ((y - Gm[j, k]) * q3(Gm[i, j]) - 0.5 * y * q1(Gm[i, j]))
                    for j in range(N) if j != i)
            err2 = max(err2, abs(s + Gt[i] @ X[k]))
    # (3) second variation
    err3 = 0.0
    h = 1e-4
    for i in range(min(N, 3)):
        for k in range(N):
            if i == k:
                continue
            y = Gm[i, k]
            v = X[k] - y * X[i]
            nv = np.linalg.norm(v)
            v /= nv
            def en(s):
                Xs = X.copy(); Xs[i] = X[i] * np.cos(s) + v * np.sin(s)
                Gs = Xs @ Xs.T
                return float(np.sum((2 - 2 * Gs[np.triu_indices(N, 1)]) ** -0.5))
            fd = (en(h) - 2 * en(0) + en(-h)) / h ** 2
            s2 = 0.0
            for j in range(N):
                if j == i:
                    continue
                x = Gm[i, j]
                if j == k:
                    s2 += 0.75 * (1 + x) ** 2 * q1(x) - 0.5 * (1 + x) * q1(x) + 0.5 * (1 - x * x) * q1(x)
                else:
                    s2 += 3 * (Gm[j, k] - x * y) ** 2 * q5(x) - (1 - y * y) * q3(x) + 0.5 * (1 - y * y) * q1(x)
            err3 = max(err3, abs(fd * (1 - y * y) - s2))
    return left, right, err2, err3


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("config")
    ap.add_argument("--solver", default="clarabel")
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--max-iter", type=int, default=200)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--save", default=None)
    ap.add_argument("--zpen", type=float, default=0.0)
    ap.add_argument("--param", action="append", default=[], help="a parameter of SDPA, KEY=VALUE (float)")
    ap.add_argument("--over", action="append", default=[], help="override a key of the configuration, KEY=JSON")
    a = ap.parse_args()
    if a.config == "selftest":
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lib"))
        for seed in range(6):
            l, r, e2, e3 = selftest(seed)
            print(f"selftest {seed}: identity {l:.9f} = {r:.9f}, difference {l - r:.2e}; S_ik against the gradient {e2:.2e}; "
                  f"second variation against a difference quotient {e3:.2e}")
        sys.exit(0)
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    rec, m, sol = run(cfg, a.solver, a.threads, a.tol, a.max_iter, a.verbose, a.save,
                      {kv.split("=")[0]: float(kv.split("=")[1]) for kv in a.param}, a.zpen)
    print(json.dumps(rec, indent=1))
    print(f"{rec['name']}: D={rec['D']} classes {rec['class_sizes']} [{rec['solver'].split()[0]} {rec['status']}, {rec['iterations']} it, "
          f"build {rec['build_s']} s, solve {rec['solve_s']} s, {rec['maxrss_mb']:.0f} MB] bound-ref {rec['minus_ref']:+.3e} "
          f"safe {rec['safe_minus_ref']:+.3e} primal {rec['primal_minus_ref']:+.3e} idres {rec['identity_residual_max']:.1e} "
          f"loss_stat {rec['loss_stat']:.1e}", file=sys.stderr)
