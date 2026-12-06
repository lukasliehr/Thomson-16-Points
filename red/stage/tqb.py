"""A barrier method for the sampled three-point bound of tq.py.  Floating point; evidence, not a certificate.

Why.  The program of tq.py has few unknowns (thousands), many sampled conditions (tens of thousands of rows, each of
which touches a few hundred unknowns) and small PSD blocks.  A general sparse interior-point solver spends seconds per
iteration on it.  Here the Newton matrix is assembled per triple type with dense products (rows of a type share their
columns) and factored by Cholesky: about a tenth of a second per step for a cell with 8 labelled points.

Method.  maximize c.x  subject to  s = A x + b > 0 (rows), X_j(x) positive definite (blocks), c.x < ref + cap.
Primal barrier: minimize  - t c.x - sum log s - sum log det X_j - log(ref + cap - c.x)  by damped Newton steps; t is
multiplied by `gamma` whenever the Newton decrement is small.  Every iterate is strictly feasible, so c.x is at every
moment a lower bound of the sampled program, and c.x + nu / t (nu = number of rows + orders of the blocks) estimates its
value from above when the iterate is centred.  That allows decisions before convergence:
    excluded   as soon as c.x - ref exceeds stop_above and a fresh random sample of the domains shows no violation;
    kept       as soon as c.x + 1.5 nu / t - ref is below stop_below.
Cutting planes with a warm start: violated random points are added as rows, and the constant c_T of their triple type
is lowered by the violation, which makes the current point strictly feasible again.
"""
import math
import time

import numpy as np
import scipy.linalg as sla

SQ2 = math.sqrt(2.0)


def _qmat(n):
    """Q (n*n, d): vec(X) = Q svec(X) in the scaling of tq.py (off-diagonal entries of svec carry sqrt 2)."""
    I = np.array([i for j in range(n) for i in range(j + 1)])
    J = np.array([j for j in range(n) for i in range(j + 1)])
    d = len(I)
    Q = np.zeros((n * n, d))
    for p in range(d):
        i, j = I[p], J[p]
        if i == j:
            Q[i * n + i, p] = 1.0
        else:
            Q[i * n + j, p] = Q[j * n + i, p] = 1.0 / SQ2
    return Q, I, J


class Barrier:
    def __init__(self, m, ng=4, ngw=4.0, nmin=None):
        self.m = m
        self.n = m.nvar
        self.c = m.objective()
        self.capv = m.ref + m.cap
        self.q = self.c.copy()                      # what the path following maximizes (c minus a penalty, see set_penalty)
        self.hmask = np.zeros(self.n, dtype=bool)   # the coefficients of the shares: free unknowns, held by the rows only
        for o in m.ih.values():
            self.hmask[o:o + m.dh] = True
        self.rho_h = 1e-7                           # the path following maximizes q.x - rho_h |shares|^2 / 2: picks the
        #                                             small solution where the sampled rows leave a share undetermined
        self.R = {}
        for T in m.T:
            self.add_points(T, m.grid_points(T, ng, ngw, (m.dh + 1) if nmin is None else nmin))
        if hasattr(m, "psd_blocks"):
            self.psd = m.psd_blocks()
        else:
            self.psd = [(m.iF[(g, j)], m.nk[j]) for g in range(m.ngr) for j in range(m.K + 1) if m.nk[j] > 0]
            self.psd += [(m.iZ[k], m.nc) for k in range(1, m.L + 1)]
        self.Q = {}
        for _, k in self.psd:
            if k not in self.Q:
                self.Q[k] = _qmat(k)

    def set_penalty(self, rho):
        """Maximize c.x - rho * (sum of the traces of the PSD blocks).  The value that is reported stays c.x."""
        self.q = self.c.copy()
        for o, k in self.psd:
            for j in range(k):
                self.q[o + j * (j + 1) // 2 + j] -= rho

    # ------------------------------------------------------------------------------------------ rows
    def add_points(self, T, P):
        if len(P) == 0:
            if T not in self.R:
                self.R[T] = dict(P=np.zeros((0, 3)), cols=None, A=None, b=np.zeros(0))
            return
        As, bs, cols = [], [], None
        for i in range(0, len(P), 3000):
            q = P[i:i + 3000]
            cols, vals, b = self.m.rows(T, q[:, 0], q[:, 1], q[:, 2])
            As.append(vals)
            bs.append(b)
        A, b = np.vstack(As), np.concatenate(bs)
        r = self.R.get(T)
        if r is None or r["A"] is None:
            self.R[T] = dict(P=np.array(P, dtype=float), cols=cols, A=A, b=b)
        else:
            assert np.array_equal(r["cols"], cols)
            r["P"] = np.vstack([r["P"], P])
            r["A"] = np.vstack([r["A"], A])
            r["b"] = np.concatenate([r["b"], b])

    def nrows(self):
        return sum(len(r["b"]) for r in self.R.values())

    def nu(self):
        return self.nrows() + 1 + sum(k for _, k in self.psd)

    def mat(self, x, o, k):
        Q, I, J = self.Q[k]
        return (Q @ x[o:o + len(I)]).reshape(k, k)

    def start(self, delta=0.05, room=1.0):
        """A strictly feasible point: small multiples of the identity for the blocks, shares zero, and every constant
        c_T so low that all rows of T have a slack of at least `room`."""
        x = np.zeros(self.n)
        for o, k in self.psd:
            for j in range(k):
                x[o + j * (j + 1) // 2 + j] = delta
        for T, r in self.R.items():
            if r["A"] is None:
                x[self.m.ic[T]] = -10.0
                continue
            x[self.m.ic[T]] = float((r["A"] @ x[r["cols"]] + r["b"]).min()) - room
        return x

    def slacks(self, x):
        return {T: (r["A"] @ x[r["cols"]] + r["b"]) for T, r in self.R.items() if r["A"] is not None}

    # ------------------------------------------------------------------------------------------ Newton
    def newton(self, x, t):
        n, c = self.n, self.c
        g = -t * c
        H = np.zeros((n, n))
        f = -t * float(c @ x)
        S = {}
        for T, r in self.R.items():
            if r["A"] is None:
                continue
            A, cols = r["A"], r["cols"]
            s = A @ x[cols] + r["b"]
            if s.min() <= 0:
                return None
            S[T] = s
            w = 1.0 / s
            g[cols] -= A.T @ w
            Aw = A * w[:, None]
            H[np.ix_(cols, cols)] += Aw.T @ Aw
            f -= float(np.log(s).sum())
        sc = self.capv - float(c @ x)
        if sc <= 0:
            return None
        g += c / sc
        nz = np.nonzero(c)[0]
        H[np.ix_(nz, nz)] += np.outer(c[nz], c[nz]) / sc ** 2
        f -= math.log(sc)
        L = []
        for o, k in self.psd:
            Q, I, J = self.Q[k]
            d = len(I)
            X = (Q @ x[o:o + d]).reshape(k, k)
            try:
                Lc = np.linalg.cholesky(X)
            except np.linalg.LinAlgError:
                return None
            Li = sla.solve_triangular(Lc, np.eye(k), lower=True)
            Xi = Li.T @ Li
            g[o:o + d] -= Q.T @ Xi.ravel()
            H[o:o + d, o:o + d] += Q.T @ np.kron(Xi, Xi) @ Q
            f -= 2.0 * float(np.log(np.diag(Lc)).sum())
            L.append(Li)
        reg = 0.0
        for _ in range(6):
            try:
                cf = sla.cho_factor(H + reg * np.eye(n) if reg else H, lower=True, check_finite=False)
                break
            except sla.LinAlgError:
                reg = max(1e-12 * float(np.abs(np.diag(H)).max()), reg * 100)
        else:
            return None
        dx = -sla.cho_solve(cf, g, check_finite=False)
        lam2 = float(-(g @ dx))
        return dx, lam2, f, S, sc, L

    def value(self, x, t):
        """Barrier function at x, or None if x is not strictly feasible."""
        c = self.c
        f = -t * float(c @ x)
        for T, r in self.R.items():
            if r["A"] is None:
                continue
            s = r["A"] @ x[r["cols"]] + r["b"]
            if s.min() <= 0:
                return None
            f -= float(np.log(s).sum())
        sc = self.capv - float(c @ x)
        if sc <= 0:
            return None
        f -= math.log(sc)
        for o, k in self.psd:
            Q, I, J = self.Q[k]
            X = (Q @ x[o:o + len(I)]).reshape(k, k)
            try:
                Lc = np.linalg.cholesky(X)
            except np.linalg.LinAlgError:
                return None
            f -= 2.0 * float(np.log(np.diag(Lc)).sum())
        return f

    def step_max(self, x, dx, S, sc, L):
        a = np.inf
        for T, r in self.R.items():
            if r["A"] is None:
                continue
            ds = r["A"] @ dx[r["cols"]]
            neg = ds < 0
            if neg.any():
                a = min(a, float((-S[T][neg] / ds[neg]).min()))
        dc = float(self.c @ dx)
        if dc > 0:
            a = min(a, sc / dc)
        for (o, k), Li in zip(self.psd, L):
            Q, I, J = self.Q[k]
            dX = (Q @ dx[o:o + len(I)]).reshape(k, k)
            lam = float(np.linalg.eigvalsh(Li @ dX @ Li.T).min())
            if lam < 0:
                a = min(a, -1.0 / lam)
        return a

    # ------------------------------------------------------------------------------------------ primal-dual
    def pd_start(self, x, mu=1.0, floor=0.0):
        """Centred duals for the strictly feasible x: z = mu / s for the rows, Y = mu X^-1 for the blocks.
        (Other choices were tried and stall: duals scaled per triple type, and a start with small slacks.)
        floor > 0 (a restart from a point near the boundary): the eigenvalues of the blocks are first raised to at least
        floor * max(1, largest eigenvalue), and the constants c_T are lowered where a row has a slack below floor; the
        changed x is returned with the duals."""
        x = x.copy()
        Y = []
        for o, k in self.psd:
            Q, I, J = self.Q[k]
            d = len(I)
            X = (Q @ x[o:o + d]).reshape(k, k)
            lam, V = np.linalg.eigh(0.5 * (X + X.T))
            if floor:
                lam = np.maximum(lam, floor * max(1.0, float(lam.max())))
                x[o:o + d] = Q.T @ ((V * lam) @ V.T).ravel()
            Y.append((V * (mu / lam)) @ V.T)
        z = {}
        for T, r in self.R.items():
            if r["A"] is None:
                continue
            sT = r["A"] @ x[r["cols"]] + r["b"]
            if floor and sT.min() < floor:
                d = floor - float(sT.min())
                x[self.m.ic[T]] -= d
                sT = sT + d
            z[T] = mu / sT
        z["cap"] = mu / (self.capv - float(self.c @ x))
        z["Y"] = Y
        return x, z

    def pd_solve(self, x, z, gap_target, stop_above=None, stop_below=None, max_it=250, ref=None, log=None, rtol=3e-5):
        """Primal-dual path following (predictor and corrector of Mehrotra) from the strictly feasible x with duals z
        (rows: z[T] > 0, cap row: z["cap"], blocks: z["Y"][j] positive definite).  x stays strictly feasible, so c.x is
        a lower bound of the sampled program at every step.  Direction (HKM for the blocks), with D = z / s:
            (A' D A + W) dx = c + A' (m / s) + mu_t svec(X^-1),     W dX = (X^-1 dX Y + Y dX X^-1) / 2,
            dz = m / s - z - D (A dx),     dY = mu_t X^-1 - Y - W dX,
        where m = mu_t for the predictor (mu_t = 0) and m = mu_t - ds_a dz_a for the corrector (mu_t = sigma mu,
        sigma = (mu_aff / mu)^3).  Returns (x, z, why, steps): why in above / below / gap / maxit / fail."""
        ref = self.m.ref if ref is None else ref
        n, c = self.n, self.c
        nz = np.nonzero(c)[0]
        cn = float(np.abs(c).max())
        nupsd = sum(k for _, k in self.psd)
        zc, Y = z["cap"], z["Y"]
        rows = [(T, r["A"], r["cols"], r["b"]) for T, r in self.R.items() if r["A"] is not None]
        for it in range(1, max_it + 1):
            S, mrows, comp = {}, 0, 0.0
            for T, A, cols, b in rows:
                sT = A @ x[cols] + b
                if sT.min() <= 0:
                    return x, z, "fail", it
                S[T] = sT
                mrows += len(sT)
                comp += float(z[T] @ sT)
            sc = self.capv - float(c @ x)
            if sc <= 0:
                return x, z, "fail", it
            comp += zc * sc
            Xs, Xis, Lis, Lyis = [], [], [], []
            for (o, k), Yj in zip(self.psd, Y):
                Q, I, J = self.Q[k]
                X = (Q @ x[o:o + len(I)]).reshape(k, k)
                try:
                    Lc = np.linalg.cholesky(X)
                    Ly = np.linalg.cholesky(Yj)
                except np.linalg.LinAlgError:
                    return x, z, "fail", it
                Li = sla.solve_triangular(Lc, np.eye(k), lower=True)
                Xs.append(X)
                Xis.append(Li.T @ Li)
                Lis.append(Li)
                Lyis.append(sla.solve_triangular(Ly, np.eye(k), lower=True))
                comp += float(np.sum(X * Yj))
            nu = mrows + 1 + nupsd
            mu = comp / nu
            H = np.zeros((n, n))
            for T, A, cols, b in rows:
                H[np.ix_(cols, cols)] += (A * (z[T] / S[T])[:, None]).T @ A
            H[np.ix_(nz, nz)] += (zc / sc) * np.outer(c[nz], c[nz])
            for (o, k), Xi, Yj in zip(self.psd, Xis, Y):
                Q, I, J = self.Q[k]
                d = len(I)
                H[o:o + d, o:o + d] += 0.5 * (Q.T @ (np.kron(Xi, Yj) + np.kron(Yj, Xi)) @ Q)
            hm = self.hmask
            H[hm, hm] += self.rho_h
            qx = self.q.copy()
            qx[hm] -= self.rho_h * x[hm]
            reg, cf = 0.0, None
            for _ in range(8):
                try:
                    cf = sla.cho_factor(H + reg * np.eye(n) if reg else H, lower=True, check_finite=False)
                    break
                except sla.LinAlgError:
                    reg = max(1e-13 * float(np.abs(np.diag(H)).max()), reg * 100)
            if cf is None:
                return x, z, "fail", it

            def direction(mut, corr):
                rhs = qx.copy()
                for T, A, cols, b in rows:
                    rhs[cols] += A.T @ ((mut - corr[T]) / S[T] if corr else np.full(len(S[T]), mut) / S[T])
                mc = mut - (corr["cap"] if corr else 0.0)
                rhs -= (mc / sc) * c
                for (o, k), Xi in zip(self.psd, Xis):
                    Q, I, J = self.Q[k]
                    rhs[o:o + len(I)] += mut * (Q.T @ Xi.ravel())
                dx = sla.cho_solve(cf, rhs, check_finite=False)
                a = np.inf
                ds, dz = {}, {}
                for T, A, cols, b in rows:
                    sT = S[T]
                    dsT = A @ dx[cols]
                    dzT = ((mut - corr[T]) if corr else mut) / sT - z[T] - (z[T] / sT) * dsT
                    ds[T], dz[T] = dsT, dzT
                    neg = dsT < 0
                    if neg.any():
                        a = min(a, float((-sT[neg] / dsT[neg]).min()))
                    neg = dzT < 0
                    if neg.any():
                        a = min(a, float((-z[T][neg] / dzT[neg]).min()))
                dsc = -float(c @ dx)
                dzc = mc / sc - zc - (zc / sc) * dsc
                if dsc < 0:
                    a = min(a, -sc / dsc)
                if dzc < 0:
                    a = min(a, -zc / dzc)
                dXs, dYs = [], []
                for (o, k), Xi, Li, Lyi, Yj in zip(self.psd, Xis, Lis, Lyis, Y):
                    Q, I, J = self.Q[k]
                    dX = (Q @ dx[o:o + len(I)]).reshape(k, k)
                    lam = float(np.linalg.eigvalsh(Li @ dX @ Li.T).min())
                    if lam < 0:
                        a = min(a, -1.0 / lam)
                    G = Xi @ dX @ Yj
                    dYj = mut * Xi - Yj - 0.5 * (G + G.T)
                    lam = float(np.linalg.eigvalsh(Lyi @ dYj @ Lyi.T).min())
                    if lam < 0:
                        a = min(a, -1.0 / lam)
                    dXs.append(dX)
                    dYs.append(dYj)
                return dx, ds, dz, dsc, dzc, dXs, dYs, a

            dx, ds, dz, dsc, dzc, dXs, dYs, a = direction(0.0, None)
            a = min(1.0, a)
            comp_a = (sc + a * dsc) * (zc + a * dzc)
            for T, A, cols, b in rows:
                comp_a += float((S[T] + a * ds[T]) @ (z[T] + a * dz[T]))
            for X, Yj, dX, dYj in zip(Xs, Y, dXs, dYs):
                comp_a += float(np.sum((X + a * dX) * (Yj + a * dYj)))
            sigma = min(1.0, max(1e-4, (max(comp_a, 0.0) / nu / mu) ** 3))
            corr = {T: ds[T] * dz[T] for T in ds}
            corr["cap"] = dsc * dzc
            dx, ds, dz, dsc, dzc, dXs, dYs, a = direction(sigma * mu, corr)
            a = min(1.0, 0.97 * a)
            x = x + a * dx
            for T in dz:
                z[T] = z[T] + a * dz[T]
            zc = zc + a * dzc
            Y = [Yj + a * dYj for Yj, dYj in zip(Y, dYs)]
            z["cap"], z["Y"] = zc, Y
            val = float(c @ x) - ref
            rd = -self.q.copy()
            rd[hm] += self.rho_h * x[hm]
            gap = 0.0
            for T, A, cols, b in rows:
                rd[cols] -= A.T @ z[T]
                gap += float(z[T] @ (S[T] + a * ds[T]))
            rd += zc * c
            gap += zc * (sc + a * dsc)
            for (o, k), X, dX, Yj in zip(self.psd, Xs, dXs, Y):
                Q, I, J = self.Q[k]
                rd[o:o + len(I)] -= Q.T @ Yj.ravel()
                gap += float(np.sum((X + a * dX) * Yj))
            rdn = float(np.abs(rd).max()) / cn
            if log:
                log(dict(step=it, val=val, mu=mu, gap=gap, rd=rdn, a=a, sigma=sigma))
            if stop_above is not None and val > stop_above:
                return x, z, "above", it
            if rdn < 1e-4 and stop_below is not None and val + 1.5 * gap < stop_below:
                return x, z, "below", it
            if gap < gap_target and rdn < rtol:
                return x, z, "gap", it
        return x, z, "maxit", it


def run(m, rounds=10, ng=4, ngw=4.0, nrand=3000, maxadd=150, tolneg=1e-9, seed=0, log=None, stop_above=2e-3, stop_below=-3e-3,
        gaps=(1e-3, 1e-4, 2e-5), threads=1, steplog=None, rho=0.0, restart=30.0, margin=1e-3):
    """The bound of the model m (tq.TQ) with cutting planes and decisions.  Returns a record with
    b: the value of the last iterate (strictly feasible on all rows) minus the reference;
    safe: that value, after the constants were lowered by the violations found in random samples, minus the violations
          found in a last validation sample, minus the reference (-inf if the cell was kept early);
    why: how it ended.  above: an iterate is above the reference by more than stop_above after the cuts of its round
         (the cell is excluded if `safe` confirms it); below: the value of the sampled program is estimated below
         ref + stop_below during a solve; low: a round converged below ref + margin (the value can only fall when
         conditions are added: not excluded by this bound); gap: converged, no decision before; fail: numerical."""
    t00 = time.time()
    rng = np.random.default_rng(seed)
    emp = m.empty_types()
    if emp:
        return dict(status="EmptyType", b=float("inf"), safe=float("inf"), rounds=0, secs=0.0, empty=[list(T) for T in emp], why="empty")
    B = Barrier(m, ng, ngw)
    if rho:
        B.set_penalty(rho)
    x = B.start()
    x, z = B.pd_start(x)
    hist = []
    why, steps = "", 0
    target = None if stop_above is None else stop_above + 0.01
    for it in range(rounds):
        t1 = time.time()
        x, z, why, nst = B.pd_solve(x, z, gaps[min(it, len(gaps) - 1)], target, stop_below, log=steplog)
        steps += nst
        val = float(B.c @ x) - m.ref
        t2 = time.time()
        if why == "gap" and margin is not None and stop_above is not None and val < margin:
            why = "low"
        if why in ("below", "fail", "low"):
            hist.append(dict(round=it, rows=B.nrows(), why=why, val=val, steps=nst, solve_s=round(t2 - t1, 1)))
            if log:
                log(hist[-1])
            break
        nadd, worst = 0, 0.0
        for T in m.T:
            R = m.random_points(T, nrand, rng)
            if len(R) == 0:
                continue
            s = m.slack(T, R, x)
            mn = float(s.min())
            worst = min(worst, mn)
            bad = np.where(s < -tolneg)[0]
            if len(bad):
                bad = bad[np.argsort(s[bad])][:maxadd]
                B.add_points(T, R[bad])
                x[m.ic[T]] -= -mn * 1.5 + 1e-8
                nadd += len(bad)
        val2 = float(B.c @ x) - m.ref
        rec = dict(round=it, rows=B.nrows(), why=why, val=val, val_after=val2, worst=worst, nadd=nadd, steps=nst,
                   solve_s=round(t2 - t1, 1), check_s=round(time.time() - t2, 1))
        hist.append(rec)
        if log:
            log(rec)
        if stop_above is not None and val2 > stop_above and (val - val2) < val2 - (margin or 0.0):
            why = "above"                                             # above after the cuts, and the cuts cost less than what is left
            break
        if nadd == 0 and why == "gap":
            break
        if stop_above is not None:
            target = stop_above + max(2e-3, 1.2 * (val - val2))
        if nadd:
            x, z = B.pd_start(x, max(1e-9, restart * (val - val2) / B.nu()), floor=1e-10)
    loss = 0.0
    decided_low = why in ("below", "fail", "low")
    if not decided_low:
        for T in m.T:
            R = m.random_points(T, nrand, rng)
            if len(R):
                mn = float(m.slack(T, R, x).min())
                if mn < 0:
                    loss += m.nT[T] * (-mn)
    val = float(B.c @ x) - m.ref
    out = dict(status="Barrier:" + why, b=val, safe=(val - loss if not decided_low else -np.inf), rounds=len(hist), steps=steps,
               secs=round(time.time() - t00, 1), rows=B.nrows(), nvar=m.nvar, hist=hist, why=why, loss=loss)
    m.x = x
    return out
