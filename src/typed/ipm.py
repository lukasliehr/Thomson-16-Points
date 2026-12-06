"""Primal-dual interior-point method for

    max  c@x   s.t.  vals_g @ x[cols_g] + const_g >= 0  (groups g),   smat(x[off:off+d]) PSD (blocks),
                     optionally E x = f (range-space elimination; the start may violate the equalities).

Dense Schur complement (n x n) assembled group-wise with BLAS-3; HKM direction for the PSD
blocks; Mehrotra predictor-corrector; infeasible start.  Float64, [N] numerical tool only.
"""
import time
import numpy as np
import scipy.linalg as sla

SQ2 = np.sqrt(2.0)
_IDX = {}


def _idx(n):
    if n not in _IDX:
        I = np.array([i for j in range(n) for i in range(j + 1)])
        J = np.array([j for j in range(n) for i in range(j + 1)])
        f = np.where(I == J, 0.5, 1 / SQ2)
        _IDX[n] = (I, J, f)
    return _IDX[n]


def smat(v, n):
    I, J, f = _idx(n)
    F = np.zeros((n, n))
    w = np.where(I == J, v, v / SQ2)
    F[I, J] = w
    F[J, I] = w
    return F


def svec(F):
    n = F.shape[0]
    I, J, f = _idx(n)
    return np.where(I == J, F[I, J], SQ2 * F[I, J])


def hkm_matrix(Finv, Z):
    """Matrix of dF -> 1/2 (Finv dF Z + Z dF Finv) in svec coordinates."""
    n = Finv.shape[0]
    I, J, f = _idx(n)

    def tr(A, B):
        return (A[np.ix_(J, I)] * B[np.ix_(J, I)].T + A[np.ix_(J, J)] * B[np.ix_(I, I)].T
                + A[np.ix_(I, I)] * B[np.ix_(J, J)].T + A[np.ix_(I, J)] * B[np.ix_(I, J)].T)
    # tr(E_p A E_q B) = f_p f_q [A[j,k]B[l,i] + A[j,l]B[k,i] + A[i,k]B[l,j] + A[i,l]B[k,j]]
    H = 0.5 * (tr(Finv, Z) + tr(Z, Finv)) * np.outer(f, f)
    return 0.5 * (H + H.T)


def max_step(L, dF):
    """largest alpha with F + alpha dF PSD, F = L L^T."""
    M = sla.solve_triangular(L, dF, lower=True)
    M = sla.solve_triangular(L, M.T, lower=True)
    lam = np.linalg.eigvalsh(0.5 * (M + M.T))[0]
    return np.inf if lam >= 0 else -1.0 / lam


class LMI:
    def __init__(self, n, c, groups, blocks, eq=None):
        self.n, self.c = n, np.asarray(c, dtype=float)
        self.eq = eq                    # optional (E, f): equality constraints E x = f (dense, full row rank)
        self.groups = groups            # list of (cols, vals, const)
        self.blocks = blocks            # list of (off, size)
        self.m = sum(len(g[2]) for g in groups)
        self.nu = self.m + sum(b[1] for b in blocks)

    def Ax(self, x):
        return [g[1] @ x[g[0]] + g[2] for g in self.groups]

    def Adx(self, x):
        return [g[1] @ x[g[0]] for g in self.groups]

    def ATy(self, ys):
        out = np.zeros(self.n)
        for g, y in zip(self.groups, ys):
            out[g[0]] += g[1].T @ y
        return out

    def schur(self, ds, Hs, reg):
        S = np.zeros((self.n, self.n))
        for g, d in zip(self.groups, ds):
            B = g[1] * d[:, None]
            S[np.ix_(g[0], g[0])] += g[1].T @ B
        for (off, size), H in zip(self.blocks, Hs):
            dd = size * (size + 1) // 2
            S[off:off + dd, off:off + dd] += H
        S[np.diag_indices(self.n)] += reg
        return S


def solve(P, tol=1e-9, maxit=150, verbose=True, x0=None, step=0.95, mu0=1e3, mu_stop=1e-12):
    n = P.n
    t0 = time.time()
    x = np.zeros(n) if x0 is None else x0.copy()
    if x0 is None:
        for off, size in P.blocks:
            x[off:off + size * (size + 1) // 2] = svec(np.eye(size))
        s = [np.maximum(v, 1.0) for v in P.Ax(x)]
        w = [np.ones_like(v) for v in s]
        Z = [np.eye(size) for off, size in P.blocks]
    else:
        # strictly feasible primal start: centered dual (s*w = mu0, Z = mu0 F^-1)
        s = P.Ax(x)
        assert min(float(v.min()) for v in s) > 0, "x0 not strictly feasible"
        w = [mu0 / v for v in s]
        Z = [mu0 * np.linalg.inv(smat(x[off:off + size * (size + 1) // 2], size)) for off, size in P.blocks]
    Eq, feq = P.eq if P.eq is not None else (None, None)
    y = np.zeros(0 if Eq is None else Eq.shape[0])
    bnorm = 1 + np.sqrt(sum(float(g[2] @ g[2]) for g in P.groups))
    cnorm = 1 + np.linalg.norm(P.c)
    hist = []
    status = "maxit"
    nstall, best = 0, None
    for it in range(maxit):
        x_prev = x.copy()
        F = [smat(x[off:off + size * (size + 1) // 2], size) for off, size in P.blocks]
        try:
            L = [np.linalg.cholesky(f) for f in F]
        except np.linalg.LinAlgError:
            status = "F_not_PD"
            break
        Finv = [sla.cho_solve((l, True), np.eye(l.shape[0])) for l in L]
        ax = P.Ax(x)
        rp = [a - si for a, si in zip(ax, s)]
        zvec = np.zeros(n)
        for (off, size), z in zip(P.blocks, Z):
            zvec[off:off + size * (size + 1) // 2] = svec(z)
        rd = -P.c - P.ATy(w) - zvec
        re = np.zeros(0)
        if Eq is not None:
            rd = rd - Eq.T @ y
            re = feq - Eq @ x
        mu = (sum(float(si @ wi) for si, wi in zip(s, w)) + sum(float(np.sum(f * z)) for f, z in zip(F, Z))) / P.nu
        pobj = float(P.c @ x)
        dobj = float(sum(g[2] @ wi for g, wi in zip(P.groups, w))) - (float(feq @ y) if Eq is not None else 0.0)
        pres = np.sqrt(sum(float(r @ r) for r in rp) + float(re @ re)) / bnorm
        dres = np.linalg.norm(rd) / cnorm
        gap = abs(dobj - pobj) / (1 + abs(pobj))
        hist.append((it, pobj, dobj, pres, dres, mu))
        if verbose:
            print(f"{it:3d} p={pobj:.12f} d={dobj:.12f} pres={pres:.2e} dres={dres:.2e} mu={mu:.2e} t={time.time()-t0:.0f}s", flush=True)
        if pres < tol and dres < tol and gap < tol:
            status = "solved"
            break
        D = [wi / si for si, wi in zip(s, w)]
        Hs = [hkm_matrix(fi, z) for fi, z in zip(Finv, Z)]
        reg = 1e-13 * max(1.0, max(float(d.max()) for d in D))
        S = P.schur(D, Hs, reg)
        try:
            cf = sla.cho_factor(S, lower=True, overwrite_a=True, check_finite=False)
        except np.linalg.LinAlgError:
            S = P.schur(D, Hs, reg * 1e4)
            try:
                cf = sla.cho_factor(S, lower=True, overwrite_a=True, check_finite=False)
            except np.linalg.LinAlgError:
                status = "schur_fail"
                break
        if Eq is not None:
            Wm = sla.cho_solve(cf, Eq.T, check_finite=False)
            Km = Eq @ Wm
            Km[np.diag_indices(len(y))] += 1e-14 * np.abs(np.diag(Km)).max()
            try:
                kf = sla.cho_factor(Km, lower=True, check_finite=False)
            except np.linalg.LinAlgError:
                status = "eq_schur_fail"
                break

        def direction(rc, RZ):
            rhs = P.ATy([r / si - d * p for r, si, d, p in zip(rc, s, D, rp)]) - rd
            for (off, size), R in zip(P.blocks, RZ):
                rhs[off:off + size * (size + 1) // 2] += svec(R)
            dx = sla.cho_solve(cf, rhs, check_finite=False)
            dy = np.zeros(0)
            if Eq is not None:
                dy = sla.cho_solve(kf, re - Eq @ dx, check_finite=False)
                dx = dx + Wm @ dy
            ds = [a + p for a, p in zip(P.Adx(dx), rp)]
            dw = [(r - wi * dsi) / si for r, wi, dsi, si in zip(rc, w, ds, s)]
            dF = [smat(dx[off:off + size * (size + 1) // 2], size) for off, size in P.blocks]
            dZ = []
            for R, fi, df, z in zip(RZ, Finv, dF, Z):
                T = fi @ df @ z
                dZ.append(R - 0.5 * (T + T.T))
            return dx, ds, dw, dF, dZ, dy

        def steps(ds, dw, dF, dZ):
            ap = ad = np.inf
            for si, dsi in zip(s, ds):
                neg = dsi < 0
                if neg.any():
                    ap = min(ap, float(np.min(-si[neg] / dsi[neg])))
            for wi, dwi in zip(w, dw):
                neg = dwi < 0
                if neg.any():
                    ad = min(ad, float(np.min(-wi[neg] / dwi[neg])))
            for l, df in zip(L, dF):
                ap = min(ap, max_step(l, df))
            for z, dz in zip(Z, dZ):
                try:
                    lz = np.linalg.cholesky(z)
                    ad = min(ad, max_step(lz, dz))
                except np.linalg.LinAlgError:
                    ad = min(ad, 0.0)
            return ap, ad

        # predictor
        rc = [-si * wi for si, wi in zip(s, w)]
        RZ = [-z for z in Z]
        dx, ds, dw, dF, dZ, dy = direction(rc, RZ)
        ap, ad = steps(ds, dw, dF, dZ)
        ap, ad = min(1.0, ap), min(1.0, ad)
        mu_aff = (sum(float((si + ap * dsi) @ (wi + ad * dwi)) for si, dsi, wi, dwi in zip(s, ds, w, dw))
                  + sum(float(np.sum((f + ap * df) * (z + ad * dz))) for f, df, z, dz in zip(F, dF, Z, dZ))) / P.nu
        sigma = min(1.0, max(1e-6, (mu_aff / mu) ** 3))
        # corrector
        rc = [sigma * mu - si * wi - dsi * dwi for si, wi, dsi, dwi in zip(s, w, ds, dw)]
        RZ = []
        for fi, z, df, dz in zip(Finv, Z, dF, dZ):
            T = fi @ df @ dz
            RZ.append(sigma * mu * fi - z - 0.5 * (T + T.T))
        dx, ds, dw, dF, dZ, dy = direction(rc, RZ)
        ap, ad = steps(ds, dw, dF, dZ)
        ap, ad = min(1.0, step * ap), min(1.0, step * ad)
        # safeguard: keep F and Z numerically positive definite (backtrack on Cholesky failure)
        for _ in range(40):
            xn = x + ap * dx
            try:
                for off, size in P.blocks:
                    np.linalg.cholesky(smat(xn[off:off + size * (size + 1) // 2], size))
                break
            except np.linalg.LinAlgError:
                ap *= 0.7
        for _ in range(40):
            Zn = [z + ad * dz for z, dz in zip(Z, dZ)]
            Zn = [0.5 * (z + z.T) for z in Zn]
            try:
                for z in Zn:
                    np.linalg.cholesky(z)
                break
            except np.linalg.LinAlgError:
                ad *= 0.7
        x = xn
        s = [si + ap * dsi for si, dsi in zip(s, ds)]
        w = [wi + ad * dwi for wi, dwi in zip(w, dw)]
        y = y + ad * dy
        Z = Zn
        nstall = nstall + 1 if min(ap, ad) < 1e-5 else 0
        if pres < 1e-9 and (best is None or pobj > best[0]):
            best = (pobj, x_prev)
        if nstall >= 4 or mu < mu_stop:
            status = "stalled" if nstall >= 4 else "mu_small"
            break
    if best is not None and best[0] > hist[-1][1] and status != "solved":
        x = best[1]                      # best strictly feasible primal iterate seen
        hist.append((hist[-1][0], best[0]) + hist[-1][2:])
    return dict(x=x, s=s, w=w, Z=Z, y=y, status=status, hist=hist, pobj=hist[-1][1], dobj=hist[-1][2],
                pres=hist[-1][3], dres=hist[-1][4], mu=hist[-1][5], iters=len(hist), time=time.time() - t0)
