"""Three-point bound of HIGH degree on a typed cell, with sampled constraints.  Floating point: the value is evidence (an
upper estimate of the value of the relaxation, corrected by the worst violation seen), not a certificate.

Why.  The typed bound of the enumeration (tb2.py / tby.py) certifies every triple type by a polynomial identity, which
limits it to degree 4 to 6.  At these degrees its three-point part does nothing for free points (STRATEGY.md, Section 1:
the model with one class has the value of the linear-programming bound, E* - 0.0885, up to degree 10), while the
untyped three-point bound of degree K = 10 to 14 with sampled constraints (tp.py) has E* - 0.021 to E* - 0.016 for the
whole problem.  Here the kernels of tp.py are used on the cells of the enumeration: the boxes of the triple types, a
constant and shares for every triple type, kernels that may depend on the class of the root, two-point terms with
class matrices (Lemma 8).

Cell: classes with sizes (labelled points: classes of one point; the free points: one class), an interval for every
pair type.  Unknowns:
  * for every root group g and every order j = 0..K a PSD matrix F[g][j] of order K - j + 1;
        S_g(u, v, t) = sum_j sum_{a,b} F[g][j][a, b] T_a(u) T_b(v) Q_j(u, v, t)
    (T: Chebyshev polynomials; Q_j: the kernels of the circle around the root, tp.Qk).  For every point r of a class of
    group g:   sum_{y, z in X} S_g(r.y, r.z, y.z) >= 0   (y and z run over all points, coincidences included);
  * PSD matrices Ct[n] over the classes, n = 1..L:   sum_{pairs} 2 C[n][cl x, cl y] P_n(x.y) >= - trace Ct[n];
  * for every pair type p and every triple type T that contains it a share h[p, T]: a polynomial of degree dh without constant
    term in the inner product of the pair (the constant is c_T); one of them (the residual one) is what the others leave of
        phi_p(w) = f(w) - S2_g(a)(w) - S2_g(b)(w) - 2 sum_n C[n][a, b] P_n(w),   S2_g(w) = 2 S_g(1, w, w) + S_g(w, w, 1);
  * a constant c_T for every triple type.
Conditions, for every triple type T = (c1, c2, c3) and all u = (c1.c2), v = (c1.c3), t = (c2.c3) in the box of T with a
PSD Gram matrix (sampled, then cutting planes):
        h[p1, T](u) + h[p2, T](v) + h[p3, T](t) - 2 [S_g1(u, v, t) + S_g2(u, t, v) + S_g3(v, t, u)] - c_T >= 0.
Then    E  >=  sum_T n_T c_T  -  sum_x S_g(x)(1, 1, 1)  -  sum_n trace Ct[n]      on the cell.
(Proof: add the conditions over all triples of points, the shares of a pair add up to phi_p, and the two families of
sums above are nonnegative.)  `check_identity` verifies this bookkeeping on a configuration.
"""
import itertools
import math
import time
from collections import Counter

import numpy as np
import scipy.sparse as sp

SQ2 = math.sqrt(2.0)
ESTAR = 92.911655302544943


def fpot(t):
    return (2.0 - 2.0 * np.asarray(t, dtype=float)) ** -0.5


def cheb(x, n):
    x = np.asarray(x, dtype=float)
    T = np.empty((n + 1,) + x.shape)
    T[0] = 1.0
    if n >= 1:
        T[1] = x
    for i in range(2, n + 1):
        T[i] = 2 * x * T[i - 1] - T[i - 2]
    return T


def legendre(x, n):
    x = np.asarray(x, dtype=float)
    P = np.empty((n + 1,) + x.shape)
    P[0] = 1.0
    if n >= 1:
        P[1] = x
    for k in range(2, n + 1):
        P[k] = ((2 * k - 1) * x * P[k - 1] - (k - 1) * P[k - 2]) / k
    return P


def Qk(u, v, t, K):
    u = np.asarray(u, dtype=float)
    Q = np.empty((K + 1,) + u.shape)
    A = t - u * v
    W = (1 - u * u) * (1 - v * v)
    Q[0] = 1.0
    if K >= 1:
        Q[1] = A
    for k in range(2, K + 1):
        Q[k] = 2 * A * Q[k - 1] - W * Q[k - 2]
    return Q


def gram(u, v, t):
    return 1 + 2 * u * v * t - u * u - v * v - t * t


def slots(T):
    c1, c2, c3 = T
    return ((c1, c2), (c1, c3), (c2, c3))


class TQ:
    def __init__(self, sizes, pair_iv, K=10, L=16, dh=8, groups=None, cap=2.0, ref=ESTAR, jmax=None, nmax=None):
        """sizes: class sizes; pair_iv: {(a, b): (lo, hi)} for a <= b (a == b only for classes of two or more points);
        groups[c]: root group of class c (default: every class its own group); cap: the objective is kept below
        ref + cap (an empty or far cell would be unbounded)."""
        self.sizes = [int(s) for s in sizes]
        self.nc = len(self.sizes)
        self.N = sum(self.sizes)
        self.K, self.L, self.dh, self.cap, self.ref = K, L, dh, cap, ref
        self.iv = {tuple(p): (float(a), float(b)) for p, (a, b) in pair_iv.items()}
        self.groups = list(groups) if groups is not None else list(range(self.nc))
        self.ngr = max(self.groups) + 1
        nc = self.nc
        self.T, self.nT = [], {}
        for T in itertools.combinations_with_replacement(range(nc), 3):
            cnt = Counter(T)
            if all(self.sizes[c] >= n for c, n in cnt.items()):
                self.T.append(T)
                self.nT[T] = math.prod(math.comb(self.sizes[c], n) for c, n in cnt.items())
        self.P = [(a, b) for a in range(nc) for b in range(a, nc) if a != b or self.sizes[a] >= 2]
        for p in self.P:
            assert p in self.iv, f"no interval for the pair type {p}"
        self.inc = {p: [] for p in self.P}
        for T in self.T:
            for p in set(slots(T)):
                rest = list(T)
                rest.remove(p[0])
                rest.remove(p[1])
                c = rest[0]
                mult = self.sizes[c] - (p[0] == c) - (p[1] == c)
                assert mult > 0
                self.inc[p].append((T, mult))
        self.res = {}
        for p in self.P:
            assert self.inc[p], f"pair type {p} in no triple type"
            self.res[p] = max(self.inc[p], key=lambda x: (x[1], x[0]))
        # layout of the unknowns
        off = 0
        self.ic = {}
        for T in self.T:
            self.ic[T] = off
            off += 1
        # orders of the blocks: K - j + 1, cut to nmax; no block (order 0) for j > jmax
        self.nk = [(min(K - j + 1, nmax or K + 1) if (jmax is None or j <= jmax) else 0) for j in range(K + 1)]
        self._iu = {}
        for n in set(self.nk) | {nc}:
            I = np.array([i for j in range(n) for i in range(j + 1)], dtype=int)
            J = np.array([j for j in range(n) for i in range(j + 1)], dtype=int)
            self._iu[n] = (I, J)
        self.iF = {}
        for g in range(self.ngr):
            for j in range(K + 1):
                self.iF[(g, j)] = off
                off += self.nk[j] * (self.nk[j] + 1) // 2
        self.ih = {}
        for p in self.P:
            for (T, mult) in self.inc[p]:
                if T != self.res[p][0]:
                    self.ih[(p, T)] = off
                    off += dh
        self.iZ = {}
        for n in range(1, L + 1):
            self.iZ[n] = off
            off += nc * (nc + 1) // 2
        self.nvar = off
        self.B1 = cheb(np.ones(1), K)[:, 0]

    # ------------------------------------------------------------------------------------------ helpers
    def _svec(self, M):
        n = M.shape[1]
        I, J = self._iu[n]
        out = M[:, I, J].copy()
        out[:, I != J] *= SQ2
        return out

    def _hat(self, p, w):
        lo, hi = self.iv[p]
        return (2 * w - lo - hi) / (hi - lo) if hi > lo else np.zeros_like(w)

    def objective(self):
        c = np.zeros(self.nvar)
        for T in self.T:
            c[self.ic[T]] = self.nT[T]
        B11 = self._svec(np.outer(self.B1, self.B1)[None])[0]
        for cl in range(self.nc):
            o = self.iF[(self.groups[cl], 0)]
            c[o:o + len(B11)] -= self.sizes[cl] * B11
        nc = self.nc
        for n in range(1, self.L + 1):
            for a in range(nc):
                c[self.iZ[n] + a * (a + 1) // 2 + a] -= 1.0
        return c

    # ------------------------------------------------------------------------------------------ rows
    def rows(self, T, u, v, t):
        """The condition of the triple type T at the points (u, v, t): slack = A x + b.  Returns (cols, vals, b):
        cols the global columns that occur, vals (npts, len(cols))."""
        u, v, t = (np.asarray(z, dtype=float) for z in (u, v, t))
        npts, K = len(u), self.K
        acc = {}

        def add(key, n, val):
            if key in acc:
                acc[key] += val
            else:
                acc[key] = np.array(val, dtype=float, copy=True) if val.shape == (npts, n) else np.broadcast_to(val, (npts, n)).copy()

        b = np.zeros(npts)
        add(("c", T), 1, -np.ones((npts, 1)))
        c1, c2, c3 = T
        for (root, p, q, r) in ((c1, u, v, t), (c2, u, t, v), (c3, v, t, u)):
            g = self.groups[root]
            Bp, Bq, Q = cheb(p, K), cheb(q, K), Qk(p, q, r, K)
            for j in range(K + 1):
                n = self.nk[j]
                C = np.einsum("ap,bp,p->pab", Bp[:n], Bq[:n], Q[j])
                add(("F", g, j), n * (n + 1) // 2, -self._svec(C + np.transpose(C, (0, 2, 1))))
        for (p, w) in zip(slots(T), (u, v, t)):
            Rt, mR = self.res[p]
            if T != Rt:
                add(("h", p, T), self.dh, cheb(self._hat(p, w), self.dh)[1:].T)
                continue
            b += fpot(w) / mR
            Bw = cheb(w, K)
            for cl in p:
                g = self.groups[cl]
                for j in range(K + 1):
                    n = self.nk[j]
                    C = np.einsum("ap,bp,p->pab", Bw[:n], Bw[:n], (1 - w * w) ** j)
                    if j == 0:
                        D = np.einsum("a,bp->pab", self.B1[:n], Bw[:n])
                        C = C + D + np.transpose(D, (0, 2, 1))
                    add(("F", g, j), n * (n + 1) // 2, -self._svec(C) / mR)
            for (T2, m2) in self.inc[p]:
                if T2 != Rt:
                    add(("h", p, T2), self.dh, -(m2 / mR) * cheb(self._hat(p, w), self.dh)[1:].T)
            if self.L:
                P = legendre(w, self.L)
                a, bb = p
                sc = (2.0 / self.sizes[a]) if a == bb else SQ2 / math.sqrt(self.sizes[a] * self.sizes[bb])
                for n in range(1, self.L + 1):
                    add(("Z", n, a, bb), 1, (-(sc / mR) * P[n])[:, None])
        cols, vals = [], []
        for key, val in acc.items():
            if key[0] == "c":
                o = self.ic[key[1]]
            elif key[0] == "F":
                o = self.iF[(key[1], key[2])]
            elif key[0] == "h":
                o = self.ih[(key[1], key[2])]
            else:
                o = self.iZ[key[1]] + key[3] * (key[3] + 1) // 2 + key[2]
            cols.append(o + np.arange(val.shape[1]))
            vals.append(val)
        return np.concatenate(cols), np.concatenate(vals, axis=1), b

    # ------------------------------------------------------------------------------------------ domains
    def box(self, T):
        return [self.iv[p] for p in slots(T)]

    def grid_points(self, T, ng=5, ngw=5.0, nmin=0):
        I = self.box(T)

        def nodes(iv):
            lo, hi = iv
            if hi <= lo:
                return np.array([lo])
            n = max(ng + int(round(ngw * (hi - lo))), nmin)
            return lo + (hi - lo) * (1 - np.cos(np.pi * np.arange(n) / (n - 1))) / 2

        g = [nodes(iv) for iv in I]
        pts = [np.stack([z.ravel() for z in np.meshgrid(g[0], g[1], g[2], indexing="ij")], axis=1)]
        ws = np.array([-1.0, 1.0])
        for (i, j, k) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):               # the surface Gram = 0, solved for the variable k
            A, B, W = (z.ravel() for z in np.meshgrid(g[i], g[j], ws, indexing="ij"))
            C = A * B + W * np.sqrt(np.maximum(0.0, (1 - A * A) * (1 - B * B)))
            ok = (C >= I[k][0]) & (C <= I[k][1])
            q = np.empty((ok.sum(), 3))
            q[:, i], q[:, j], q[:, k] = A[ok], B[ok], C[ok]
            pts.append(q)
        p = np.vstack(pts)
        p = p[gram(p[:, 0], p[:, 1], p[:, 2]) >= -1e-10]
        return np.unique(np.round(p, 12), axis=0)

    def random_points(self, T, n, rng):
        """Random points of the domain of T: uniform in the angles, a part of them on the surface Gram = 0."""
        I = self.box(T)
        lo = np.array([math.acos(min(1.0, iv[1])) for iv in I])
        hi = np.array([math.acos(max(-1.0, iv[0])) for iv in I])
        a = lo[None] + (hi - lo)[None] * rng.random((n, 3))
        edge = rng.random(n)
        for (i, j, k) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            sel = (edge < 0.1 * (k + 1)) & (edge >= 0.1 * k)
            s = rng.random(n) < 0.5
            a[sel & s, k] = a[sel & s, i] + a[sel & s, j]
            a[sel & ~s, k] = np.abs(a[sel & ~s, i] - a[sel & ~s, j])
        sel = (edge >= 0.3) & (edge < 0.36)
        a[sel, 2] = 2 * math.pi - a[sel, 0] - a[sel, 1]
        ok = np.all((a >= lo[None] - 1e-12) & (a <= hi[None] + 1e-12), axis=1)
        ok &= (a[:, 0] <= a[:, 1] + a[:, 2] + 1e-12) & (a[:, 1] <= a[:, 0] + a[:, 2] + 1e-12) & (a[:, 2] <= a[:, 0] + a[:, 1] + 1e-12)
        ok &= a.sum(axis=1) <= 2 * math.pi + 1e-12
        return np.cos(a[ok])

    def empty_types(self):
        """Triple types whose box contains no PSD Gram matrix (then the cell is empty)."""
        out = []
        for T in self.T:
            I = self.box(T)
            lo = [math.acos(min(1.0, iv[1])) for iv in I]
            hi = [math.acos(max(-1.0, iv[0])) for iv in I]
            bad = lo[0] > hi[1] + hi[2] or lo[1] > hi[0] + hi[2] or lo[2] > hi[0] + hi[1] or sum(lo) > 2 * math.pi
            if bad:
                out.append(T)
        return out

    # ------------------------------------------------------------------------------------------ the program
    def assemble(self, pts):
        """pts: {T: array (n, 3)} -> (A csr, b)."""
        R, C, V, bs = [], [], [], []
        r0 = 0
        for T in self.T:
            p = pts.get(T)
            if p is None or len(p) == 0:
                continue
            for i in range(0, len(p), 4000):
                q = p[i:i + 4000]
                cols, vals, b = self.rows(T, q[:, 0], q[:, 1], q[:, 2])
                n = len(q)
                R.append(np.repeat(r0 + np.arange(n), len(cols)))
                C.append(np.tile(cols, n))
                V.append(vals.ravel())
                bs.append(b)
                r0 += n
        A = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(r0, self.nvar))
        return A, np.concatenate(bs)

    def slack(self, T, p, x):
        out = np.empty(len(p))
        for i in range(0, len(p), 4000):
            q = p[i:i + 4000]
            cols, vals, b = self.rows(T, q[:, 0], q[:, 1], q[:, 2])
            out[i:i + 4000] = vals @ x[cols] + b
        return out

    def solve(self, A, b, tol=1e-9, threads=1, verbose=False, max_iter=200):
        import clarabel
        n = self.nvar
        cobj = self.objective()
        blocks = [sp.csc_matrix(-A), sp.csc_matrix(cobj[None, :])]
        rhs = [b, np.array([self.ref + self.cap])]
        cones = [clarabel.NonnegativeConeT(A.shape[0] + 1)]
        for g in range(self.ngr):
            for j in range(self.K + 1):
                d = self.nk[j] * (self.nk[j] + 1) // 2
                o = self.iF[(g, j)]
                blocks.append(sp.csc_matrix((-np.ones(d), (np.arange(d), o + np.arange(d))), shape=(d, n)))
                rhs.append(np.zeros(d))
                if d:
                    cones.append(clarabel.PSDTriangleConeT(self.nk[j]))
        d = self.nc * (self.nc + 1) // 2
        for k in range(1, self.L + 1):
            o = self.iZ[k]
            blocks.append(sp.csc_matrix((-np.ones(d), (np.arange(d), o + np.arange(d))), shape=(d, n)))
            rhs.append(np.zeros(d))
            cones.append(clarabel.PSDTriangleConeT(self.nc) if self.nc > 1 else clarabel.NonnegativeConeT(1))
        Acl = sp.vstack(blocks, format="csc")
        st = clarabel.DefaultSettings()
        st.verbose = bool(verbose)
        st.max_iter = max_iter
        st.tol_gap_abs = 10 * tol
        st.tol_gap_rel = tol
        st.tol_feas = tol
        st.max_threads = threads
        sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), -cobj, Acl, np.concatenate(rhs), cones, st).solve()
        x = np.array(sol.x)
        return x, str(sol.status), sol.iterations, float(cobj @ x)

    def run(self, rounds=8, ng=4, ngw=4.0, nrand=3000, maxadd=150, tolneg=1e-8, threads=1, seed=0, log=None, stop_above=None, tol=1e-7,
            stop_below=None, tol0=1e-5, keep=0.02, minkeep=40):
        """Cutting planes with an active set.  All points ever generated form a pool; a round solves with the active
        points only.  After a round the slack is evaluated on the whole pool and on fresh random points; the next active
        set is the points of the pool with slack below `keep` (at least `minkeep` per triple type) and the violated
        random points.  The first round uses the tolerance tol0.
        Returns a record; `safe` is the value minus the violations found (pool and random points), both minus the
        reference.  stop_above: stop when a corrected value above ref + stop_above is reached.  stop_below: stop when the
        value of a round is below ref + stop_below (the value of a program with a part of the conditions is an upper
        bound for the value with all of them, so the cell is then not excluded by this bound)."""
        t0 = time.time()
        rng = np.random.default_rng(seed)
        emp = self.empty_types()
        if emp:
            return dict(status="EmptyType", b=float("inf"), safe=float("inf"), rounds=0, secs=0.0, empty=[list(T) for T in emp])
        pool = {T: self.grid_points(T, ng, ngw) for T in self.T}
        act = {T: np.ones(len(pool[T]), dtype=bool) for T in self.T}
        hist = []
        x, val, status = None, None, ""
        for it in range(rounds):
            t1 = time.time()
            A, b = self.assemble({T: pool[T][act[T]] for T in self.T})
            t2 = time.time()
            x, status, iters, val = self.solve(A, b, threads=threads, tol=(tol0 if it == 0 else tol))
            t3 = time.time()
            good = status.startswith(("Solved", "AlmostSolved"))
            loss, nadd, worst = 0.0, 0, 0.0
            for T in self.T:
                sp_ = self.slack(T, pool[T], x) if len(pool[T]) else np.zeros(0)
                R = self.random_points(T, nrand, rng)
                s = self.slack(T, R, x) if len(R) else np.zeros(0)
                m = min(float(sp_.min()) if len(sp_) else 0.0, float(s.min()) if len(s) else 0.0)
                worst = min(worst, m)
                if m < 0:
                    loss += self.nT[T] * (-m)
                newact = sp_ < keep
                if newact.sum() < minkeep and len(sp_):
                    newact[np.argsort(sp_)[:minkeep]] = True
                nadd += int(((sp_ < -tolneg) & ~act[T]).sum())
                bad = np.where(s < -tolneg)[0]
                if len(bad):
                    bad = bad[np.argsort(s[bad])][:maxadd]
                    pool[T] = np.vstack([pool[T], R[bad]])
                    newact = np.concatenate([newact, np.ones(len(bad), dtype=bool)])
                    nadd += len(bad)
                act[T] = newact
            rec = dict(round=it, rows=int(A.shape[0]), nvar=self.nvar, status=status, iters=int(iters), b=val - self.ref, safe=val - loss - self.ref,
                       worst=worst, nadd=nadd, build_s=round(t2 - t1, 1), solve_s=round(t3 - t2, 1), check_s=round(time.time() - t3, 1))
            hist.append(rec)
            if log:
                log(rec)
            if nadd == 0 and it > 0:
                break
            if stop_above is not None and good and rec["safe"] > stop_above:
                break
            if stop_below is not None and good and rec["b"] < stop_below:
                break
        ok = [r for r in hist if r["status"].startswith(("Solved", "AlmostSolved"))] or hist
        best = max(ok, key=lambda r: r["safe"])
        self.x = x
        return dict(status=hist[-1]["status"], b=hist[-1]["b"], safe=best["safe"], rounds=len(hist), secs=round(time.time() - t0, 1),
                    rows=hist[-1]["rows"], nvar=self.nvar, hist=hist)

    # ------------------------------------------------------------------------------------------ check
    def blocks(self, x, g, j):
        n = self.nk[j]
        I, J = self._iu[n]
        o = self.iF[(g, j)]
        v = x[o:o + n * (n + 1) // 2].copy()
        v[I != J] /= SQ2
        F = np.zeros((n, n))
        F[I, J] = v
        F[J, I] = v
        return F

    def check_identity(self, x, Y, cls):
        """Y: (N, 3) unit vectors, cls[i]: class of point i.  Returns (E, bound, slack sum, kernel sum, zonal sum): for a
        correct bookkeeping E = bound + slack sum + kernel sum + zonal sum, where the last two are the nonnegative sums
        of the head (the zonal one including the trace), and the slack sum is over all triples of points."""
        G = Y @ Y.T
        Np = len(Y)
        E = sum(float(fpot(G[i, j])) for i in range(Np) for j in range(i + 1, Np))
        bound = float(self.objective() @ x)
        ssum = 0.0
        for i, j, l in itertools.combinations(range(Np), 3):
            o = sorted([(cls[i], i), (cls[j], j), (cls[l], l)])
            T = tuple(c for c, _ in o)
            a, bb, c = (q for _, q in o)
            ssum += float(self.slack(T, np.array([[G[a, bb], G[a, c], G[bb, c]]]), x)[0])
        ksum = 0.0
        K = self.K
        for r in range(Np):
            g = self.groups[cls[r]]
            u = np.repeat(G[r], Np)
            v = np.tile(G[r], Np)
            t = G.ravel()
            Bu, Bv, Q = cheb(np.clip(u, -1, 1), K), cheb(np.clip(v, -1, 1), K), Qk(u, v, t, K)
            for j in range(K + 1):
                n = self.nk[j]
                F = self.blocks(x, g, j)
                ksum += float(np.einsum("ab,ap,bp,p->", F, Bu[:n], Bv[:n], Q[j]))
        zsum = 0.0
        nc = self.nc
        for n in range(1, self.L + 1):
            I, J = self._iu[nc]
            v = x[self.iZ[n]:self.iZ[n] + nc * (nc + 1) // 2].copy()
            v[I != J] /= SQ2
            Ct = np.zeros((nc, nc))
            Ct[I, J] = v
            Ct[J, I] = v
            Cm = Ct / np.sqrt(np.outer(self.sizes, self.sizes))
            P = legendre(np.clip(G, -1, 1), n)[n]
            zsum += float(sum(Cm[cls[i], cls[j]] * P[i, j] for i in range(Np) for j in range(Np)))
        return E, bound, ssum, ksum, zsum


def cell_of_key(key, theta, top=0.76, N=16):
    """Sizes and intervals of the cell of a pattern of the enumeration (as enum16solve.make_cfg)."""
    import enum16 as e
    n, adj, closed = e.pat_of_key(key)
    iv = {}
    for a in range(n):
        for b in range(a + 1, n):
            iv[(a, b)] = (theta, top) if (adj[a] >> b) & 1 else (-1.0, theta)
    if n < N:
        for a in range(n):
            iv[(a, n)] = (-1.0, theta if (closed >> a) & 1 else top)
        if N - n >= 2:
            iv[(n, n)] = (-1.0, top)
    sizes = [1] * n + ([N - n] if n < N else [])
    return sizes, iv
