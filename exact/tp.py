"""Two-point (Delsarte-Yudin LP) and untyped three-point (Cohn-Woo) lower bounds for
E_s(X) = sum_{i<j} |x_i - x_j|^{-s} on S^{d-1}, d = 3 or 4.  Floating point, sampled constraints
with cutting planes: the values are numerical evidence (upper estimates of the true relaxation values), not certificates.

Three-point bound.  f(t) = (2-2t)^(-s/2).  For PSD matrices F_k (k = 0..K, order K-k+1) put
  S(u,v,t) = sum_k sum_{i,j} F_k[i,j] b_i(u) b_j(v) Q_k(u,v,t),
  Q_k = ((1-u^2)(1-v^2))^{k/2} P_k^{(d-1)}( (t-uv)/sqrt((1-u^2)(1-v^2)) )      (Chebyshev T_k for d=3, Legendre for d=4).
Sum of S over all ordered triples (x,y,z) of points (root x), coincidences included, is >= 0.  Hence if
  lam(u,v,t) = (f(u)+f(v)+f(t))/(N-2) - c - Sym6 S(u,v,t)
               - (2/(N-2)) sum_{w in {u,v,t}} [S(w,w,1) + S(1,w,w) + S(w,1,w)] - N S(1,1,1)/C(N,3)   >= 0
on the domain {lo <= u,v,t <= tmax, Gram >= 0}, then E >= C(N,3) c for all configurations with inner products in [lo, tmax].

usage: tp.py D S N K [tmax=auto] [lo=-1] [rounds=6] [threads=2] [candfile|-] [lpdeg=0]
"""
import sys, json, time, math
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

SQ2 = math.sqrt(2.0)


def fpot(t, s):
    return (2.0 - 2.0 * t) ** (-0.5 * s)


# ----------------------------------------------------------------------------- polynomials
def cheb(x, n):
    x = np.asarray(x, dtype=float)
    T = np.empty((n + 1,) + x.shape)
    T[0] = 1.0
    if n >= 1:
        T[1] = x
    for i in range(2, n + 1):
        T[i] = 2 * x * T[i - 1] - T[i - 2]
    return T


def gegen_norm(x, n, d):
    """Zonal polynomials P_k of S^{d-1} normalized by P_k(1) = 1, k = 0..n, at x."""
    x = np.asarray(x, dtype=float)
    P = np.empty((n + 1,) + x.shape)
    P[0] = 1.0
    if n >= 1:
        P[1] = x
    lam = 0.5 * (d - 2)
    for k in range(2, n + 1):
        if d == 2:
            P[k] = 2 * x * P[k - 1] - P[k - 2]
        else:
            # (k + 2 lam - 1) P_k = 2 (k + lam - 1) x P_{k-1} - (k - 1) P_{k-2}   (normalized Gegenbauer)
            P[k] = (2 * (k + lam - 1) * x * P[k - 1] - (k - 1) * P[k - 2]) / (k + 2 * lam - 1)
    return P


def Qk(u, v, t, K, d):
    """Three-point kernels rooted at a point of S^{d-1}: zonal polynomials of the sphere S^{d-2} of the root's complement."""
    u = np.asarray(u, dtype=float)
    Q = np.empty((K + 1,) + u.shape)
    A = t - u * v
    W = (1 - u * u) * (1 - v * v)
    Q[0] = 1.0
    if K >= 1:
        Q[1] = A
    lam = 0.5 * (d - 3)                       # Gegenbauer index of S^{d-2}: d=3 -> 0 (Chebyshev), d=4 -> 1/2 (Legendre)
    for k in range(2, K + 1):
        if d == 3:
            Q[k] = 2 * A * Q[k - 1] - W * Q[k - 2]
        else:
            Q[k] = (2 * (k + lam - 1) * A * Q[k - 1] - (k - 1) * W * Q[k - 2]) / (k + 2 * lam - 1)
    return Q


# ----------------------------------------------------------------------------- LP bound
def lp_bound(N, d, s, deg=24, ngrid=4000, tcap=0.9995, marked=None):
    """max (N^2 g_0 - N g(1))/2, g = sum g_k P_k, g_k >= 0 (k>=1), g <= f on [-1, tcap] (grid).
    Returns (bound, coefficients)."""
    # Chebyshev-like grid, denser near the ends
    th = np.linspace(0, np.pi, ngrid)
    t = np.unique(np.concatenate([-np.cos(th) * (1 + tcap) / 2 + (tcap - 1) / 2, [-1.0, tcap]]))
    t = t[(t >= -1) & (t <= tcap)]
    P = gegen_norm(t, deg, d)                       # (deg+1, npts)
    cobj = -np.concatenate([[N * N / 2.0 - N / 2.0], -np.full(deg, N / 2.0)])   # maximize N^2 g0/2 - N sum g_k/2
    A = P.T
    b = fpot(t, s)
    bounds = [(None, None)] + [(0, None)] * deg
    r = linprog(cobj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if r.status != 0:
        return None, None
    return -r.fun, r.x


def lp_slack_cut(N, d, s, coef, Estar, tlo=0.0):
    """Largest t with f(t) - g(t) <= Estar - LP bound: every configuration with E <= Estar has all inner products below it."""
    deg = len(coef) - 1
    bound = (N * N * coef[0] - N * coef.sum()) / 2.0
    budget = Estar - bound
    t = np.linspace(tlo, 0.9999, 200001)
    sl = fpot(t, s) - coef @ gegen_norm(t, deg, d)
    ok = np.where(sl <= budget)[0]
    return (float(t[ok[-1]]) if len(ok) else tlo), float(bound)


# ----------------------------------------------------------------------------- three-point model
class TP:
    def __init__(self, N, K, d=3, s=1.0, lo=-1.0, tmax=0.8, lpdeg=0):
        self.N, self.K, self.d, self.s, self.lo, self.tmax = N, K, d, s, lo, tmax
        self.lpdeg = lpdeg
        self.nk = [K - k + 1 for k in range(K + 1)]
        self.off = [1]
        for n in self.nk:
            self.off.append(self.off[-1] + n * (n + 1) // 2)
        self.offlp = self.off[-1]               # columns a_1..a_lpdeg >= 0 of the two-point terms sum_{x,y} P_k(x.y) >= 0
        self.nvar = self.offlp + lpdeg
        self.ntri = N * (N - 1) * (N - 2) // 6
        self._iu = []
        for n in self.nk:
            I = np.array([i for j in range(n) for i in range(j + 1)])
            J = np.array([j for j in range(n) for i in range(j + 1)])
            self._iu.append((I, J))

    def basis(self, x, n):
        # Chebyshev polynomials in the variable mapped from [lo, tmax'] to [-1, 1]; tmax' = max(tmax, ...) is fixed at 1
        # so that the value at 1 (used by the coincidence terms) is inside the interval of orthogonality.
        return cheb(x, n - 1)

    def _svec(self, M, k):
        I, J = self._iu[k]
        out = M[:, I, J].copy()
        out[:, I != J] *= SQ2
        return out

    def rows(self, u, v, t):
        """lam(u,v,t) = A @ x + b with x = [c, svec F_0, ..., svec F_K]."""
        u, v, t = (np.asarray(z, dtype=float) for z in (u, v, t))
        npts, N, K, d = len(u), self.N, self.K, self.d
        A = np.zeros((npts, self.nvar))
        A[:, 0] = -1.0
        b = (fpot(u, self.s) + fpot(v, self.s) + fpot(t, self.s)) / (N - 2)
        Bu, Bv, Bt = (self.basis(z, K + 1) for z in (u, v, t))
        B1 = self.basis(np.ones(1), K + 1)[:, 0]
        arrangements = [(Bu, Bv, Qk(u, v, t, K, d)), (Bu, Bt, Qk(u, t, v, K, d)), (Bv, Bt, Qk(v, t, u, K, d))]
        for k in range(K + 1):
            n = self.nk[k]
            M = np.zeros((npts, n, n))
            for (Ba, Bb, Q) in arrangements:
                C = np.einsum("ip,jp,p->pij", Ba[:n], Bb[:n], Q[k])
                M += C + np.transpose(C, (0, 2, 1))        # (root; y,z) and (root; z,y)
            for (Bw, w) in ((Bu, u), (Bv, v), (Bt, t)):
                C = np.einsum("ip,jp,p->pij", Bw[:n], Bw[:n], (1 - w * w) ** k)
                if k == 0:
                    D = np.einsum("i,jp->pij", B1[:n], Bw[:n])
                    C = C + D + np.transpose(D, (0, 2, 1))
                M += (2.0 / (N - 2)) * C
            if k == 0:
                M += (N / self.ntri) * np.outer(B1[:n], B1[:n])[None]
            A[:, self.off[k]:self.off[k + 1]] = -self._svec(M, k)
        if self.lpdeg:
            Pu, Pv, Pt = (gegen_norm(z, self.lpdeg, d) for z in (u, v, t))
            A[:, self.offlp:] = -((2.0 / (N - 2)) * (Pu[1:] + Pv[1:] + Pt[1:]).T + N / self.ntri)
        return A, b

    # --- domain sampling (sorted u <= v <= t) ---
    def in_domain(self, p):
        u, v, t = p[:, 0], p[:, 1], p[:, 2]
        g = 1 + 2 * u * v * t - u * u - v * v - t * t
        return (g >= -1e-12) & (u >= self.lo - 1e-12) & (t <= self.tmax + 1e-12)

    def grid(self, n, nw):
        lo, hi = self.lo, self.tmax
        g = 0.5 * (lo + hi) + 0.5 * (hi - lo) * np.cos(np.pi * (np.arange(n) + 0.5) / n)
        g = np.concatenate([[lo], g[::-1], [hi]])
        w = np.cos(np.pi * np.arange(nw) / (nw - 1))
        A, B, W = (z.ravel() for z in np.meshgrid(g, g, w, indexing="ij"))
        C = A * B + W * np.sqrt(np.maximum(0, (1 - A * A) * (1 - B * B)))
        p = np.sort(np.stack([A, B, C], axis=1), axis=1)
        p = p[self.in_domain(p)]
        return np.unique(np.round(p, 12), axis=0)

    def random(self, n, rng):
        lo, hi = self.lo, self.tmax
        A = rng.uniform(lo, hi, n)
        B = rng.uniform(lo, hi, n)
        W = np.cos(rng.uniform(0, np.pi, n))
        edge = rng.random(n) < 0.2
        W[edge] = np.sign(W[edge])
        C = A * B + W * np.sqrt(np.maximum(0, (1 - A * A) * (1 - B * B)))
        p = np.sort(np.stack([A, B, C], axis=1), axis=1)
        return p[self.in_domain(p)]

    def solve(self, A, b, tol=1e-10, threads=2, verbose=False, max_iter=300):
        import clarabel
        n = self.nvar
        blocks = [sp.csc_matrix(-A)]
        rhs = [b]
        cones = [clarabel.NonnegativeConeT(A.shape[0])]
        for k in range(self.K + 1):
            dk = self.off[k + 1] - self.off[k]
            blocks.append(sp.csc_matrix((-np.ones(dk), (np.arange(dk), self.off[k] + np.arange(dk))), shape=(dk, n)))
            rhs.append(np.zeros(dk))
            cones.append(clarabel.PSDTriangleConeT(self.nk[k]))
        if self.lpdeg:
            L = self.lpdeg
            blocks.append(sp.csc_matrix((-np.ones(L), (np.arange(L), self.offlp + np.arange(L))), shape=(L, n)))
            rhs.append(np.zeros(L))
            cones.append(clarabel.NonnegativeConeT(L))
        Acl = sp.vstack(blocks, format="csc")
        q = np.zeros(n)
        q[0] = -1.0
        st = clarabel.DefaultSettings()
        st.verbose = bool(verbose)
        st.max_iter = max_iter
        st.tol_gap_abs = tol
        st.tol_gap_rel = tol
        st.tol_feas = tol
        st.max_threads = threads
        sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, Acl, np.concatenate(rhs), cones, st).solve()
        return np.array(sol.x), str(sol.status), sol.iterations

    def blocks(self, x):
        out = []
        for k in range(self.K + 1):
            n = self.nk[k]
            F = np.zeros((n, n))
            I, J = self._iu[k]
            v = x[self.off[k]:self.off[k + 1]].copy()
            v[I != J] /= SQ2
            F[I, J] = v
            F[J, I] = v
            out.append(F)
        return out


def three_point(N, K, d=3, s=1.0, lo=-1.0, tmax=0.8, rounds=6, n=None, nw=None, nrand=300000, maxadd=3000,
                tolneg=1e-9, threads=2, seed=0, extra=None, verbose=False, log=None, lpdeg=0):
    """Sampled three-point bound with cutting planes. extra: array of (u,v,t) points always included (e.g. candidate triples)."""
    rng = np.random.default_rng(seed)
    m = TP(N, K, d, s, lo, tmax, lpdeg)
    n = n or max(14, K + 8)
    nw = nw or max(9, K + 3)
    S = m.grid(n, nw)
    if extra is not None and len(extra):
        e = np.sort(np.asarray(extra, dtype=float), axis=1)
        e = e[m.in_domain(e)]
        S = np.vstack([S, np.unique(np.round(e, 12), axis=0)])
    hist = []
    x = None
    for it in range(rounds):
        t0 = time.time()
        A, b = m.rows(S[:, 0], S[:, 1], S[:, 2])
        x, status, iters = m.solve(A, b, threads=threads, verbose=verbose)
        e = m.ntri * x[0]
        R = m.random(nrand, rng)
        vals = np.empty(len(R))
        for i in range(0, len(R), 20000):
            Ar, br = m.rows(R[i:i + 20000, 0], R[i:i + 20000, 1], R[i:i + 20000, 2])
            vals[i:i + 20000] = Ar @ x + br
        bad = np.where(vals < -tolneg)[0]
        bad = bad[np.argsort(vals[bad])][:maxadd]
        rec = dict(round=it, rows=int(len(S)), e=float(e), status=status, iters=int(iters), minslack=float(vals.min()),
                   nadd=int(len(bad)), secs=time.time() - t0)
        hist.append(rec)
        if log:
            log(rec)
        if len(bad) == 0:
            break
        S = np.vstack([S, R[bad]])
    # conservative value: shift c by the worst violation seen (each triple loses at most |minslack|)
    worst = min(0.0, hist[-1]["minslack"])
    e_corr = m.ntri * (x[0] + worst)
    return dict(e=hist[-1]["e"], e_corr=float(e_corr), hist=hist, x=x, model=m)


def triples_of(Y):
    G = Y @ Y.T
    N = len(Y)
    out = [[G[a, b], G[a, c], G[b, c]] for a in range(N) for b in range(a + 1, N) for c in range(b + 1, N)]
    return np.array(out)


if __name__ == "__main__":
    d, s, N, K = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    tmax = sys.argv[5] if len(sys.argv) > 5 else "auto"
    lo = float(sys.argv[6]) if len(sys.argv) > 6 else -1.0
    rounds = int(sys.argv[7]) if len(sys.argv) > 7 else 6
    threads = int(sys.argv[8]) if len(sys.argv) > 8 else 2
    cand = sys.argv[9] if len(sys.argv) > 9 and sys.argv[9] != "-" else f"../runs/cand/cand_d{d}_s{s:g}_N{N}.npz"
    lpdeg = int(sys.argv[10]) if len(sys.argv) > 10 else 0
    z = np.load(cand)
    Y, Estar = z["Y"], float(z["E"])
    lb, coef = lp_bound(N, d, s)
    cut, lbv = lp_slack_cut(N, d, s, coef, Estar)
    tm = min(0.999, cut + 1e-3) if tmax == "auto" else float(tmax)
    print(f"N={N} d={d} s={s:g} E*={Estar:.12f} LP={lb:.9f} (gap {Estar - lb:.3e}) LP separation t<{cut:.4f}; using tmax={tm:.4f}", flush=True)
    r = three_point(N, K, d, s, lo, tm, rounds=rounds, threads=threads, extra=triples_of(Y), lpdeg=lpdeg,
                    log=lambda rec: print("  ", json.dumps(rec), flush=True))
    print(f"RESULT N={N} d={d} s={s:g} K={K} tmax={tm:.4f} lo={lo} E*={Estar:.12f} LP_gap={Estar - lb:.6e} "
          f"TP={r['e']:.10f} gap={Estar - r['e']:.6e} gap_corr={Estar - r['e_corr']:.6e}", flush=True)
