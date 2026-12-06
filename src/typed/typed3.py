"""Typed (P/R) three-point bound for the Coulomb energy on S^2 -- float builder.

Conventions follow Prev/Thomson-Problem/cases/N14/proofs/global-cap/paper/thomson14.tex,
Section 3 (types, pair classes, shares, slacks).  Everything here is [N] numerical
exploration; nothing in this file is a proof.

Variable vector x = [c_PPR, c_PRR, c_RRR, ba_1..ba_J, cb_1..cb_J, svec(F blocks)...]
(svec = upper triangle, column-major, off-diagonals scaled by sqrt(2): Clarabel order).

lambda_pattern(u,v,t) = rows(pattern, u, v, t) @ x + const(pattern, u, v, t)
e = obj @ x.
"""
import numpy as np

SQ2 = np.sqrt(2.0)


import os
# Extrapolation: the sphere and the exponent are switchable.  EXTRAP_DIM = 3 (S^2, kernels of the circle) or 4 (S^3,
# Legendre kernels of the two-sphere of the root's complement); EXTRAP_S = Riesz exponent (1 Coulomb, 2 harmonic on S^3).
_DIM = int(os.environ.get("EXTRAP_DIM", "3"))
_SEXP = float(os.environ.get("EXTRAP_S", "1"))


def phi(s):
    return (2.0 - 2.0 * np.asarray(s, dtype=float)) ** (-0.5 * _SEXP)


def cheb(x, n):
    x = np.asarray(x, dtype=float)
    T = np.empty((n + 1,) + x.shape)
    T[0] = 1.0
    if n >= 1:
        T[1] = x
    for i in range(2, n + 1):
        T[i] = 2 * x * T[i - 1] - T[i - 2]
    return T


def Qk(u, v, t, K):
    u = np.asarray(u, dtype=float)
    Q = np.empty((K + 1,) + u.shape)
    Q[0] = 1.0
    if K >= 1:
        Q[1] = t - u * v
    w = (1 - u * u) * (1 - v * v)
    for k in range(2, K + 1):
        if _DIM == 3:
            Q[k] = 2 * (t - u * v) * Q[k - 1] - w * Q[k - 2]
        else:
            Q[k] = ((2 * k - 1) * (t - u * v) * Q[k - 1] - (k - 1) * w * Q[k - 2]) / k
    return Q


class TypedModel:
    """P/R typing: n_P = 2 (selected pair), n_R = N-2."""

    def __init__(self, N, K, J=None, ppbasis=2, kmax=None):
        self.N, self.K = N, K
        self.J = 2 * K if J is None else J
        self.kmax = K if kmax is None else kmax
        self.nPPR = N - 2
        self.nPRR = (N - 2) * (N - 3)          # 2 * C(N-2, 2)
        self.nRRR = (N - 2) * (N - 3) * (N - 4) // 6
        # blocks
        self.blocks = []       # (root, k, nP, nR)
        self.boff = {}
        off = 3 + 2 * self.J
        for root in "PR":
            for k in range(self.kmax + 1):
                nfull = K - k + 1
                nP = min(nfull, ppbasis) if root == "P" else nfull
                nR = nfull
                n = nP + nR
                self.boff[(root, k)] = (off, nP, nR)
                self.blocks.append((root, k, nP, nR))
                off += n * (n + 1) // 2
        self.nvar = off
        # objective e = sum mult*c - 2 sing_P - (N-2) sing_R
        obj = np.zeros(self.nvar)
        obj[0], obj[1], obj[2] = self.nPPR, self.nPRR, self.nRRR
        for root, mult in (("P", 2.0), ("R", float(N - 2))):
            o, nP, nR = self.boff[(root, 0)]
            n = nP + nR
            M = np.zeros((1, n, n))
            if root == "P":
                M[0, :nP, :nP] = 1.0
            else:
                M[0, nP:, nP:] = 1.0
            obj[o:o + n * (n + 1) // 2] -= mult * self._svec(M)[0]
        self.obj = obj

    # ---- helpers -------------------------------------------------------
    @staticmethod
    def _svec(M):
        """M: (npts, n, n) symmetric -> (npts, n(n+1)/2) scaled svec (col-major upper)."""
        n = M.shape[1]
        iu = [(i, j) for j in range(n) for i in range(j + 1)]
        I = np.array([p[0] for p in iu])
        Jx = np.array([p[1] for p in iu])
        out = M[:, I, Jx].copy()
        out[:, I != Jx] *= SQ2
        return out

    @staticmethod
    def smat(v, n):
        F = np.zeros((n, n))
        idx = 0
        for j in range(n):
            for i in range(j + 1):
                if i == j:
                    F[i, i] = v[idx]
                else:
                    F[i, j] = F[j, i] = v[idx] / SQ2
                idx += 1
        return F

    def _sl(self, root, k, typ):
        o, nP, nR = self.boff[(root, k)]
        return slice(0, nP) if typ == "P" else slice(nP, nP + nR)

    def _newM(self, npts):
        return {(r, k): np.zeros((npts, nP + nR, nP + nR)) for (r, k, nP, nR) in self.blocks}

    def _add_kernel(self, M, coef, root, ty, tz, a, b, c):
        """add coef * K_root(y,z) with <root,y>=a (type ty), <root,z>=b (type tz), <y,z>=c."""
        K = self.K
        Ta, Tb = cheb(a, K), cheb(b, K)
        Q = Qk(a, b, c, K)
        for k in range(self.kmax + 1):
            sy, sz = self._sl(root, k, ty), self._sl(root, k, tz)
            ny, nz = sy.stop - sy.start, sz.stop - sz.start
            C = np.einsum("ip,jp,p->pij", Ta[:ny], Tb[:nz], Q[k])
            Mb = M[(root, k)]
            # sum_ij F[(ty,i),(tz,j)] C_ij = <F, sym placement>
            Mb[:, sy, sz] += 0.5 * coef * C
            Mb[:, sz, sy] += 0.5 * coef * np.transpose(C, (0, 2, 1))

    def _add_g(self, M, coef, X, sig, s):
        """add coef * g_X(s; sig)."""
        K = self.K
        Ts = cheb(s, K)
        w = 1 - s * s
        for k in range(self.kmax + 1):
            sl = self._sl(X, k, sig)
            n = sl.stop - sl.start
            C = np.einsum("ip,jp,p->pij", Ts[:n], Ts[:n], w ** k)
            M[(X, k)][:, sl, sl] += coef * C
        # 2 sum_ij F0[(X,i),(sig,j)] T_i(1) T_j(s)
        sx, ss = self._sl(X, 0, X), self._sl(X, 0, sig)
        nx, ns = sx.stop - sx.start, ss.stop - ss.start
        C = np.einsum("i,jp->pij", np.ones(nx), Ts[:ns])
        Mb = M[(X, 0)]
        Mb[:, sx, ss] += coef * C
        Mb[:, ss, sx] += coef * np.transpose(C, (0, 2, 1))

    def _pack(self, M, extra):
        npts = extra.shape[0]
        A = np.zeros((npts, self.nvar))
        A[:, :3 + 2 * self.J] = extra
        for (r, k, nP, nR) in self.blocks:
            o = self.boff[(r, k)][0]
            n = nP + nR
            A[:, o:o + n * (n + 1) // 2] = self._svec(M[(r, k)])
        return A

    # ---- slack rows ----------------------------------------------------
    def rows(self, pattern, u, v, t):
        """Return (A, b): lambda_pattern(u,v,t) = A @ x + b."""
        u, v, t = (np.asarray(z, dtype=float) for z in (u, v, t))
        npts = u.shape[0]
        N, J = self.N, self.J
        M = self._newM(npts)
        extra = np.zeros((npts, 3 + 2 * J))
        b = np.zeros(npts)
        Tu, Tv, Tt = cheb(u, J)[1:].T, cheb(v, J)[1:].T, cheb(t, J)[1:].T   # (npts, J)
        BA, CB = slice(3, 3 + J), slice(3 + J, 3 + 2 * J)
        if pattern == "PPR":
            # (P,Q,r): u=<P,Q>, v=<P,r>, t=<Q,r>
            extra[:, 0] = -1.0
            extra[:, BA] += Tv + Tt
            b += phi(u) / (N - 2)
            self._add_g(M, -2.0 / (N - 2), "P", "P", u)
            self._add_kernel(M, -2.0, "P", "P", "R", u, v, t)   # K_P(Q,r)
            self._add_kernel(M, -2.0, "P", "P", "R", u, t, v)   # K_Q(P,r)
            self._add_kernel(M, -2.0, "R", "P", "P", v, t, u)   # K_r(P,Q)
        elif pattern == "PRR":
            # (P,r,s): u=<P,r>, v=<P,s>, t=<r,s>
            extra[:, 1] = -1.0
            extra[:, CB] += Tt
            extra[:, BA] -= (Tu + Tv) / (N - 3)
            b += (phi(u) + phi(v)) / (N - 3)
            for s in (u, v):
                self._add_g(M, -1.0 / (N - 3), "P", "R", s)
                self._add_g(M, -1.0 / (N - 3), "R", "P", s)
            self._add_kernel(M, -2.0, "P", "R", "R", u, v, t)   # K_P(r,s)
            self._add_kernel(M, -2.0, "R", "P", "R", u, t, v)   # K_r(P,s)
            self._add_kernel(M, -2.0, "R", "P", "R", v, t, u)   # K_s(P,r)
        elif pattern == "RRR":
            extra[:, 2] = -1.0
            extra[:, CB] -= 2.0 * (Tu + Tv + Tt) / (N - 4)
            b += (phi(u) + phi(v) + phi(t)) / (N - 4)
            for s in (u, v, t):
                self._add_g(M, -2.0 / (N - 4), "R", "R", s)
            self._add_kernel(M, -2.0, "R", "R", "R", u, v, t)
            self._add_kernel(M, -2.0, "R", "R", "R", u, t, v)
            self._add_kernel(M, -2.0, "R", "R", "R", v, t, u)
        else:
            raise ValueError(pattern)
        return self._pack(M, extra), b

    def rows_chunked(self, pattern, pts, chunk=4000):
        As, bs = [], []
        for i in range(0, len(pts), chunk):
            p = pts[i:i + chunk]
            A, b = self.rows(pattern, p[:, 0], p[:, 1], p[:, 2])
            As.append(A)
            bs.append(b)
        return np.vstack(As), np.concatenate(bs)

    # ---- PSD part evaluated on a configuration (for the identity test) ----
    def blocks_of(self, x):
        out = {}
        for (r, k, nP, nR) in self.blocks:
            o = self.boff[(r, k)][0]
            n = nP + nR
            out[(r, k)] = self.smat(x[o:o + n * (n + 1) // 2], n)
        return out


def gram3(u, v, t):
    return 1 + 2 * u * v * t - u * u - v * v - t * t


def config_triples(X, iP=(0, 1)):
    """Triple inner-product types of configuration X (N,3) with P = iP."""
    N = len(X)
    G = X @ X.T
    P, Q = iP
    R = [i for i in range(N) if i not in iP]
    ppr = np.array([[G[P, Q], G[P, r], G[Q, r]] for r in R])
    prr = np.array([[G[p, R[a]], G[p, R[b]], G[R[a], R[b]]]
                    for p in iP for a in range(len(R)) for b in range(a + 1, len(R))])
    rrr = np.array([[G[R[a], R[b]], G[R[a], R[c]], G[R[b], R[c]]]
                    for a in range(len(R)) for b in range(a + 1, len(R)) for c in range(b + 1, len(R))])
    return {"PPR": ppr, "PRR": prr, "RRR": rrr}


def energy(X):
    G = X @ X.T
    iu = np.triu_indices(len(X), 1)
    return float(np.sum(phi(G[iu])))
