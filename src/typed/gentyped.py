"""General typed three-point bound (arbitrary number of point types) -- float builder, [N] only.

Conventions: thomson14.tex Section 3.  A typing assigns each of the N points a type with
prescribed cardinalities n_tau.  For root type X and Fourier mode k there is one PSD block
F_X^(k) indexed by (neighbour type sigma, Chebyshev index i < nb(X, sigma, k)).

Rows are produced pattern-wise in compressed form: (cols, dense values, const).
"""
import numpy as np
from itertools import combinations_with_replacement
from math import comb
from typed3 import cheb, Qk, phi

SQ2 = np.sqrt(2.0)
_BASIS = "gegen"          # "cheb" (paper convention), "gegen" (orthonormal for weight (1-u^2)^k), "labels"
LABELS = np.zeros(0)      # label set for _BASIS == "labels" (must contain 1.0 for the self term) / "jets" (labels only)
JET_R, JET_J = 0.002, 1   # tube radius and jet order for _BASIS == "jets"
MS_H, MS_NC, MS_W, MS_J, MS_KNOTS = 0.83, 16, 0.02, 1, None   # parameters for _BASIS == "multi"


def set_multi(h, nc, w, J, labels):
    """Configure the multi-scale radial space."""
    global _BASIS, LABELS, MS_H, MS_NC, MS_W, MS_J, MS_KNOTS
    _BASIS, LABELS, MS_H, MS_NC, MS_W, MS_J = "multi", np.asarray(labels, dtype=float), h, nc, w, J
    inner = np.linspace(-1.0, h, nc - 2)[1:-1]
    MS_KNOTS = np.concatenate([[-1.0] * 4, inner, [h] * 4])
    assert len(MS_KNOTS) - 4 == nc
    return inner


def basis(k, x, n):
    """Polynomial basis p_0..p_n used in mode k, evaluated at x: array (n+1, npts).
    Any polynomial basis is admissible in Lemma pd; 'gegen' is the orthonormal family for the
    weight (1-u^2)^k on [-1,1] (well conditioned moment matrices)."""
    x = np.asarray(x, dtype=float)
    if _BASIS == "cheb":
        return cheb(x, n)
    if _BASIS == "multi":
        # multi-scale radial space (N24/CAP_STRATEGY_2026-11-18.md §3.5): index 0 = self indicator,
        # then MS_NC clamped cubic B-splines on [-1, MS_H], then smooth bump jets (1-s^2)^3 s^d,
        # s = (x - L_i)/MS_W, d <= MS_J, at every label.  Truncation to the first n+1 functions
        # gives "coarse only" (n = MS_NC) or the full space.
        from scipy.interpolate import BSpline
        P = np.zeros((n + 1,) + x.shape)
        P[0] = (np.abs(x - 1.0) < 1e-9)
        tk = MS_KNOTS
        ins = (x >= -1.0) & (x <= MS_H)
        if ins.any():
            xi = np.clip(x[ins], tk[3], tk[-4])
            D = BSpline.design_matrix(xi, tk, 3).toarray()
            for j in range(min(MS_NC, n)):
                P[1 + j][ins] = D[:, j]
        for i, L in enumerate(LABELS):
            sx = (x - L) / MS_W
            inside = np.abs(sx) < 1.0
            bump = np.where(inside, (1.0 - sx * sx) ** 3, 0.0)
            for d in range(MS_J + 1):
                idx = 1 + MS_NC + i * (MS_J + 1) + d
                if idx <= n:
                    P[idx] = bump * sx ** d
        return P
    if _BASIS == "jets":
        # local jets at the labels: index 0 = self indicator (x = 1); then for label i and order d
        # ((x - L_i)/JET_R)^d on the tube |x - L_i| <= JET_R, zero elsewhere (discontinuous, admissible)
        P = np.zeros((n + 1,) + x.shape)
        P[0] = (np.abs(x - 1.0) < 1e-9)
        for i, L in enumerate(LABELS):
            sx = (x - L) / JET_R
            inside = np.abs(sx) <= 1.0 + 1e-9
            for d in range(JET_J + 1):
                idx = 1 + i * (JET_J + 1) + d
                if idx <= n:
                    P[idx] = np.where(inside, sx ** d, 0.0)
        return P
    if _BASIS == "labels":
        # label-resolved (discrete) radial basis: indicator of the i-th label; only meaningful at labels
        P = np.zeros((n + 1,) + x.shape)
        for i in range(min(n + 1, len(LABELS))):
            P[i] = (np.abs(x - LABELS[i]) < 1e-7)
        return P
    from math import lgamma, pi, log, exp, sqrt
    mu0 = exp(0.5 * log(pi) + lgamma(k + 1) - lgamma(k + 1.5))
    P = np.empty((n + 1,) + x.shape)
    P[0] = 1.0 / sqrt(mu0)
    beta = lambda m: m * (m + 2 * k) / ((2 * m + 2 * k + 1) * (2 * m + 2 * k - 1))
    if n >= 1:
        P[1] = x * P[0] / sqrt(beta(1))
    for m in range(1, n):
        P[m + 1] = (x * P[m] - sqrt(beta(m)) * P[m - 1]) / sqrt(beta(m + 1))
    return P


class GenModel:
    def __init__(self, names, counts, K, nb, J=None, kmax=None, Jfun=None, Jf=None, ngroup=None, nq=0, naz=0):
        """nq / naz: number of radial basis functions of the meridional / azimuthal stability
        (second-variation) multiplier blocks per neighbour type (0: none).  Scope [MIN]."""
        """Jf: degree of the directed force (stationarity) multiplier polynomials f_ab (None: none).
        With force terms the identity is E - e = sum lambda + PSD - Z_f, Z_f = 0 at stationary points."""
        """nb(X, sigma, k) -> basis size (0 allowed).  Types are indices 0..T-1."""
        self.names, self.n = list(names), list(counts)
        self.T = len(names)
        self.N = sum(counts)
        self.K = K
        self.J = 2 * K if J is None else J
        self.kmax = K if kmax is None else kmax
        T = self.T
        # patterns: multisets a<=b<=c
        self.patterns = []
        for a, b, c in combinations_with_replacement(range(T), 3):
            mult = {}
            for t in (a, b, c):
                mult[t] = mult.get(t, 0) + 1
            if all(self.n[t] >= m for t, m in mult.items()):
                cnt = 1
                for t, m in mult.items():
                    cnt *= comb(self.n[t], m)
                self.patterns.append(((a, b, c), cnt))
        self.pidx = {p: i for i, (p, _) in enumerate(self.patterns)}
        npat = len(self.patterns)
        # pair classes and shares
        self.m = {}          # (a,b) -> {c: m_c}
        self.c0 = {}         # residual third type
        self.shoff = {}      # (a,b,c) -> offset of free share coefficients
        self.Jab = {}        # (a,b) -> degree of the free share polynomials of this pair class
        off = npat
        for a in range(T):
            for b in range(a, T):
                if a == b and self.n[a] < 2:
                    continue
                mc = {c: self.n[c] - (c == a) - (c == b) for c in range(T)}
                mc = {c: v for c, v in mc.items() if v > 0}
                if not mc:
                    continue
                self.m[(a, b)] = mc
                c0 = max(mc, key=lambda c: (mc[c], c))
                self.c0[(a, b)] = c0
                self.Jab[(a, b)] = self.J if Jfun is None else Jfun(a, b)
                for c in mc:
                    if c != c0:
                        self.shoff[(a, b, c)] = off
                        off += self.Jab[(a, b)]
        # directed force multipliers f_ab (one polynomial per ordered pair of types)
        self.Jf = Jf
        self.foff = {}
        if Jf is not None:
            for a in range(T):
                for b in range(T):
                    if a != b or self.n[a] >= 2:
                        self.foff[(a, b)] = off
                        off += Jf + 1
        self.nscal = off
        # blocks
        self.blk = {}        # (X,k) -> (off, size, {sigma: slice})
        self.blist = []
        for X in range(T):
            for k in range(self.kmax + 1):
                # ngroup(X, s): neighbour types with the same label share one slice of the block
                # ("root-fine, neighbour-coarse" kernels: a linear restriction of the full typed family)
                sl, pos, seen = {}, 0, {}
                for s in range(T):
                    q = nb(X, s, k)
                    if q > 0:
                        lab = s if ngroup is None else ngroup(X, s)
                        if lab not in seen:
                            seen[lab] = slice(pos, pos + q)
                            pos += q
                        sl[s] = seen[lab]
                if pos == 0:
                    continue
                self.blk[(X, k)] = (off, pos, sl)
                self.blist.append((X, k, off, pos))
                off += pos * (pos + 1) // 2
        # stability blocks: key (X, -1) meridional, (X, -2) azimuthal; indexed by (neighbour type, p)
        self.nq, self.naz = nq, naz
        for fam, q in ((-1, nq), (-2, naz)):
            if q <= 0:
                continue
            for X in range(T):
                sl, pos = {}, 0
                for s2 in range(T):
                    if s2 != X or self.n[X] >= 2:
                        sl[s2] = slice(pos, pos + q)
                        pos += q
                self.blk[(X, fam)] = (off, pos, sl)
                self.blist.append((X, fam, off, pos))
                off += pos * (pos + 1) // 2
        self.nvar = off
        # objective: e = sum_pi N_pi c_pi - sum_tau n_tau sing_tau
        obj = np.zeros(self.nvar)
        for i, (p, cnt) in enumerate(self.patterns):
            obj[i] = cnt
        for X in range(T):
            if (X, 0) in self.blk and X in self.blk[(X, 0)][2]:
                o, size, sl = self.blk[(X, 0)]
                M = np.zeros((1, size, size))
                q = sl[X].stop - sl[X].start
                one = basis(0, np.array([1.0]), K)[:q, 0]
                M[0, sl[X], sl[X]] = np.outer(one, one)
                obj[o:o + size * (size + 1) // 2] -= self.n[X] * svec(M)[0]
        self.obj = obj

    # ------------------------------------------------------------------
    def _M(self, M, key, npts):
        if key not in M:
            M[key] = np.zeros((npts, self.blk[key][1], self.blk[key][1]))
        return M[key]

    def _kern(self, M, npts, coef, root, ty, tz, a, b, c):
        """coef * K_root(y,z): <root,y>=a (type ty), <root,z>=b (type tz), <y,z>=c."""
        K = self.K
        Q = None
        for k in range(self.kmax + 1):
            key = (root, k)
            if key not in self.blk:
                continue
            sl = self.blk[key][2]
            if ty not in sl or tz not in sl:
                continue
            if Q is None:
                Q = Qk(a, b, c, K)
            Ta, Tb = basis(k, a, K - k), basis(k, b, K - k)
            sy, sz = sl[ty], sl[tz]
            ny, nz = sy.stop - sy.start, sz.stop - sz.start
            C = np.einsum("ip,jp,p->pij", Ta[:ny], Tb[:nz], Q[k])
            Mb = self._M(M, key, npts)
            Mb[:, sy, sz] += 0.5 * coef * C
            Mb[:, sz, sy] += 0.5 * coef * np.transpose(C, (0, 2, 1))

    def _g(self, M, npts, coef, X, sig, s):
        """coef * g_X(s; sig) (pair {x in X, y in sig}, contributions rooted at x)."""
        K = self.K
        w = 1 - s * s
        for k in range(self.kmax + 1):
            key = (X, k)
            if key not in self.blk or sig not in self.blk[key][2]:
                continue
            sl = self.blk[key][2][sig]
            q = sl.stop - sl.start
            Ts = basis(k, s, K - k)
            C = np.einsum("ip,jp,p->pij", Ts[:q], Ts[:q], w ** k)
            self._M(M, key, npts)[:, sl, sl] += coef * C
        key = (X, 0)
        if key in self.blk and X in self.blk[key][2] and sig in self.blk[key][2]:
            sx, ss = self.blk[key][2][X], self.blk[key][2][sig]
            nx, ns = sx.stop - sx.start, ss.stop - ss.start
            Ts = basis(0, s, K)
            one = basis(0, np.array([1.0]), K)[:nx, 0]
            C = np.einsum("i,jp->pij", one, Ts[:ns])
            Mb = self._M(M, key, npts)
            Mb[:, sx, ss] += coef * C
            Mb[:, ss, sx] += coef * np.transpose(C, (0, 2, 1))

    def _share(self, M, extra, bvec, npts, coef, a, b, c, s):
        """coef * psi_{ab->c}(s)."""
        if a > b:
            a, b = b, a
        J = self.Jab[(a, b)]
        TJ = cheb(s, J)[1:].T
        if c != self.c0[(a, b)]:
            o = self.shoff[(a, b, c)]
            extra[:, o:o + J] += coef * TJ
            return
        mc = self.m[(a, b)]
        f = coef / mc[c]
        bvec += f * phi(s)
        self._g(M, npts, -f, a, b, s)
        self._g(M, npts, -f, b, a, s)
        if self.nq > 0 or self.naz > 0:
            self._stab_pair(M, npts, -f, a, b, s)
            self._stab_pair(M, npts, -f, b, a, s)
        for c2, m2 in mc.items():
            if c2 != c:
                o = self.shoff[(a, b, c2)]
                extra[:, o:o + J] -= f * m2 * TJ

    # ---- stability (second variation along fields anchored at the root) -------------------
    @staticmethod
    def _dphi(s):
        return (2.0 - 2.0 * s) ** (-1.5)

    @staticmethod
    def _d2phi(s):
        return 3.0 * (2.0 - 2.0 * s) ** (-2.5)

    def _stab_pair(self, M, npts, coef, X, sig, s):
        """coef * [pair {x in X, y in sig} rooted at x] : alpha_y^2 d0(h_y), h_y = s."""
        for fam, q in ((-1, self.nq), (-2, self.naz)):
            if q <= 0 or sig not in self.blk[(X, fam)][2]:
                continue
            sl = self.blk[(X, fam)][2][sig]
            B = cheb(s, q - 1)
            if fam == -1:
                d0 = self._d2phi(s) * (1 - s * s) ** 2 - self._dphi(s) * s * (1 - s * s)
            else:
                d0 = -self._dphi(s) * s * (1 - s * s)
            self._M(M, (X, fam), npts)[:, sl, sl] += coef * np.einsum("ip,jp,p->pij", B, B, d0)

    def _stab_triple(self, M, npts, coef, root, ty, tz, a, b, c):
        """coef * [pair {y,z} seen from the root]: heights a=<root,y>, b=<root,z>, c=<y,z>."""
        p1, p2 = self._dphi(c), self._d2phi(c)
        for fam, q in ((-1, self.nq), (-2, self.naz)):
            if q <= 0:
                continue
            sl = self.blk[(root, fam)][2]
            if ty not in sl or tz not in sl:
                continue
            sy, sz = sl[ty], sl[tz]
            By, Bz = cheb(a, q - 1), cheb(b, q - 1)
            if fam == -1:
                Pyz = p2 * (b - a * c) ** 2 - p1 * c * (1 - a * a)
                Pzy = p2 * (a - b * c) ** 2 - p1 * c * (1 - b * b)
                Ryz = p2 * (b - a * c) * (a - b * c) + p1 * (1 - a * a - b * b + a * b * c)
            else:
                G3 = 1 + 2 * a * b * c - a * a - b * b - c * c
                Pyz = p2 * G3 - p1 * c * (1 - a * a)
                Pzy = p2 * G3 - p1 * c * (1 - b * b)
                Ryz = -p2 * G3 + p1 * (c - a * b)
            Mb = self._M(M, (root, fam), npts)
            Mb[:, sy, sy] += coef * np.einsum("ip,jp,p->pij", By, By, Pyz)
            Mb[:, sz, sz] += coef * np.einsum("ip,jp,p->pij", Bz, Bz, Pzy)
            C = coef * np.einsum("ip,jp,p->pij", By, Bz, Ryz)
            Mb[:, sy, sz] += C
            Mb[:, sz, sy] += np.transpose(C, (0, 2, 1))

    def stab_direct(self, x, X, types):
        """sum over roots of <G_root, S(X; root)> straight from the definition (identity test)."""
        Fb = self.blocks_of(x)
        N = len(X)
        Gm = np.clip(X @ X.T, -1, 1)
        tot = 0.0
        for fam, q in ((-1, self.nq), (-2, self.naz)):
            if q <= 0:
                continue
            for r in range(N):
                o, size, sl = self.blk[(types[r], fam)]
                S = np.zeros((size, size))
                others = [i for i in range(N) if i != r]
                emb = {}
                for i in others:
                    e = np.zeros(size)
                    e[sl[types[i]]] = cheb(np.array([Gm[r, i]]), q - 1)[:, 0]
                    emb[i] = e
                for ii, i in enumerate(others):
                    h = Gm[r, i]
                    d0 = (self._d2phi(h) * (1 - h * h) ** 2 - self._dphi(h) * h * (1 - h * h)) if fam == -1 \
                        else (-self._dphi(h) * h * (1 - h * h))
                    S += d0 * np.outer(emb[i], emb[i])
                    for j in others[ii + 1:]:
                        a, b, c = Gm[r, i], Gm[r, j], Gm[i, j]
                        p1, p2 = self._dphi(c), self._d2phi(c)
                        if fam == -1:
                            Pyz = p2 * (b - a * c) ** 2 - p1 * c * (1 - a * a)
                            Pzy = p2 * (a - b * c) ** 2 - p1 * c * (1 - b * b)
                            Ryz = p2 * (b - a * c) * (a - b * c) + p1 * (1 - a * a - b * b + a * b * c)
                        else:
                            G3 = 1 + 2 * a * b * c - a * a - b * b - c * c
                            Pyz = p2 * G3 - p1 * c * (1 - a * a)
                            Pzy = p2 * G3 - p1 * c * (1 - b * b)
                            Ryz = -p2 * G3 + p1 * (c - a * b)
                        S += Pyz * np.outer(emb[i], emb[i]) + Pzy * np.outer(emb[j], emb[j]) \
                            + Ryz * (np.outer(emb[i], emb[j]) + np.outer(emb[j], emb[i]))
                tot += float(np.sum(Fb[(types[r], fam)] * S))
        return tot

    def _force(self, extra, a, b, c, u, v, t):
        """+Gamma^f_abc(u,v,t) (R7 stationary provider, Section 2): sum over triples = Z_f."""
        Jf, N = self.Jf, self.N
        dphi = lambda s: (2.0 - 2.0 * s) ** (-1.5)
        Tu, Tv, Tt = cheb(u, Jf).T, cheb(v, Jf).T, cheb(t, Jf).T
        pu, pv, pt = dphi(u), dphi(v), dphi(t)

        def add(key, coef, Tm):
            o = self.foff[key]
            extra[:, o:o + Jf + 1] += coef[:, None] * Tm
        # pair terms d^f/(N-2)
        for (x, y, s, ps, Ts) in ((a, b, u, pu, Tu), (a, c, v, pv, Tv), (b, c, t, pt, Tt)):
            w = ps * (1 - s * s) / (N - 2)
            add((x, y), w, Ts)
            add((y, x), w, Ts)
        # triple terms
        add((a, c), pu * (t - u * v), Tv)
        add((a, b), pv * (t - u * v), Tu)
        add((b, c), pu * (v - u * t), Tt)
        add((b, a), pt * (v - u * t), Tu)
        add((c, b), pv * (u - v * t), Tt)
        add((c, a), pt * (u - v * t), Tv)

    def force_Z(self, x, X, types):
        """Z_f(X) straight from the definition (for the identity test)."""
        Jf = self.Jf
        G = np.clip(X @ X.T, -1, 1)
        N = len(X)
        Z = 0.0
        for i in range(N):
            g = np.zeros(3)
            V = np.zeros(3)
            for j in range(N):
                if j == i:
                    continue
                s = G[i, j]
                tang = X[j] - s * X[i]
                g += (2 - 2 * s) ** (-1.5) * tang
                o = self.foff[(types[i], types[j])]
                V += float(cheb(np.array([s]), Jf)[:, 0] @ x[o:o + Jf + 1]) * tang
            Z += g @ V
        return Z

    def rows(self, pat, u, v, t):
        """pat=(a,b,c) sorted types; x in a, y in b, z in c; u=<x,y>, v=<x,z>, t=<y,z>.
        Returns (cols, vals, const): lambda = vals @ x[cols] + const."""
        a, b, c = pat
        u, v, t = (np.asarray(z, dtype=float) for z in (u, v, t))
        npts = u.shape[0]
        M = {}
        extra = np.zeros((npts, self.nscal))
        bvec = np.zeros(npts)
        extra[:, self.pidx[pat]] = -1.0
        self._share(M, extra, bvec, npts, 1.0, b, c, a, t)
        self._share(M, extra, bvec, npts, 1.0, a, c, b, v)
        self._share(M, extra, bvec, npts, 1.0, a, b, c, u)
        if self.Jf is not None:
            self._force(extra, a, b, c, u, v, t)
        if self.nq > 0 or self.naz > 0:
            self._stab_triple(M, npts, -1.0, a, b, c, u, v, t)
            self._stab_triple(M, npts, -1.0, b, a, c, u, t, v)
            self._stab_triple(M, npts, -1.0, c, a, b, v, t, u)
        self._kern(M, npts, -2.0, a, b, c, u, v, t)     # K_x(y,z)
        self._kern(M, npts, -2.0, b, a, c, u, t, v)     # K_y(x,z)
        self._kern(M, npts, -2.0, c, a, b, v, t, u)     # K_z(x,y)
        cols = [np.nonzero(np.abs(extra).max(axis=0) > 0)[0]]
        vals = [extra[:, cols[0]]]
        for key, Mb in M.items():
            o, size, _ = self.blk[key]
            sv = svec(Mb)
            nz = np.nonzero(np.abs(sv).max(axis=0) > 0)[0]
            cols.append(o + nz)
            vals.append(sv[:, nz])
        return np.concatenate(cols), np.hstack(vals), bvec

    def blocks_of(self, x):
        return {(X, k): smat(x[o:o + s * (s + 1) // 2], s) for (X, k, o, s) in self.blist}


_SV = {}


def _svidx(n):
    if n not in _SV:
        I = np.array([i for j in range(n) for i in range(j + 1)])
        Jx = np.array([j for j in range(n) for i in range(j + 1)])
        _SV[n] = (I, Jx, I != Jx)
    return _SV[n]


def svec(M):
    n = M.shape[1]
    I, Jx, od = _svidx(n)
    out = M[:, I, Jx].copy()
    out[:, od] *= SQ2
    return out


def smat(v, n):
    I, Jx, od = _svidx(n)
    F = np.zeros((n, n))
    w = np.array(v, dtype=float).copy()
    w[od] /= SQ2
    F[I, Jx] = w
    F[Jx, I] = w
    return F


def triples_by_pattern(model, X, types):
    """Ordered representatives (u,v,t) of all triples of configuration X by sorted-type pattern."""
    N = len(X)
    G = X @ X.T
    out = {p: [] for p, _ in model.patterns}
    for i in range(N):
        for j in range(i + 1, N):
            for k in range(j + 1, N):
                idx = sorted((i, j, k), key=lambda q: types[q])
                x, y, z = idx
                out[(types[x], types[y], types[z])].append((G[x, y], G[x, z], G[y, z]))
    return {p: np.array(v).reshape(-1, 3) for p, v in out.items()}
