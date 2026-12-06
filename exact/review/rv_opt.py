#!/usr/bin/env python3
"""Reviewer's optimizer (standard library only): least value of  sum_pairs f(t) + extra(t)  over the configurations of a
cell, by an augmented Lagrangian with L-BFGS.  Used to look for configurations of a cell below its certified bound.

A cell here: class of every point (list cls), and for every pair type (a, b), a <= b: (lo, hi, extra coefficients).
The intervals handed to the optimizer may be shrunk by a small amount so that the final point is strictly inside.
"""
import math
import random


def lbfgs(fun, x0, maxit=400, m=12, gtol=1e-11, ftol=0.0):
    """Minimizes fun (returns value, gradient).  Returns (x, f, |g|_inf, iterations)."""
    x = list(x0)
    n = len(x)
    f, g = fun(x)
    S, Yv, R = [], [], []
    it = 0
    for it in range(1, maxit + 1):
        gn = max(abs(v) for v in g)
        if gn < gtol:
            break
        # two-loop recursion
        q = list(g)
        al = []
        for s, y, r in zip(reversed(S), reversed(Yv), reversed(R)):
            a = r * sum(si * qi for si, qi in zip(s, q))
            al.append(a)
            q = [qi - a * yi for qi, yi in zip(q, y)]
        if S:
            gam = sum(si * yi for si, yi in zip(S[-1], Yv[-1])) / sum(yi * yi for yi in Yv[-1])
        else:
            gam = 1.0 / max(1.0, math.sqrt(sum(v * v for v in g)))
        q = [gam * qi for qi in q]
        for (s, y, r), a in zip(zip(S, Yv, R), reversed(al)):
            b = r * sum(yi * qi for yi, qi in zip(y, q))
            q = [qi + (a - b) * si for qi, si in zip(q, s)]
        d = [-qi for qi in q]
        dg = sum(di * gi for di, gi in zip(d, g))
        if dg >= 0:                                      # not a descent direction: restart with the gradient
            d = [-gi for gi in g]
            dg = -sum(gi * gi for gi in g)
            S, Yv, R = [], [], []
        step = 1.0
        ok = False
        for _ in range(40):
            xn = [xi + step * di for xi, di in zip(x, d)]
            fn, gn_ = fun(xn)
            if fn <= f + 1e-4 * step * dg:
                ok = True
                break
            step *= 0.5
        if not ok:
            break
        s = [a - b for a, b in zip(xn, x)]
        y = [a - b for a, b in zip(gn_, g)]
        sy = sum(a * b for a, b in zip(s, y))
        if sy > 1e-14 * math.sqrt(sum(a * a for a in s) * sum(b * b for b in y)):
            S.append(s)
            Yv.append(y)
            R.append(1.0 / sy)
            if len(S) > m:
                S.pop(0)
                Yv.pop(0)
                R.pop(0)
        df = f - fn
        x, f, g = xn, fn, gn_
        if df <= ftol * max(1.0, abs(f)) and ftol > 0:
            break
    return x, f, max(abs(v) for v in g), it


class Cell:
    def __init__(self, cls, pairs, shrink=1e-9):
        """pairs: {(a, b): (lo, hi, extra)} with floats."""
        self.cls = list(cls)
        self.N = N = len(cls)
        self.idx = [(i, j) for i in range(N) for j in range(i + 1, N)]
        self.lo, self.hi, self.ex, self.dex = [], [], [], []
        self.lo0, self.hi0 = [], []
        for i, j in self.idx:
            a, b = cls[i], cls[j]
            if a > b:
                a, b = b, a
            lo, hi, extra = pairs[(a, b)]
            self.lo0.append(lo)
            self.hi0.append(hi)
            self.lo.append(lo + shrink)
            self.hi.append(hi - shrink)
            self.ex.append(list(extra))
            self.dex.append([k * c for k, c in enumerate(extra)][1:])
        self.M = len(self.idx)

    def unpack(self, y):
        X = []
        nr = []
        for i in range(self.N):
            a, b, c = y[3 * i], y[3 * i + 1], y[3 * i + 2]
            n = math.sqrt(a * a + b * b + c * c)
            nr.append(n)
            X.append((a / n, b / n, c / n))
        return X, nr

    def value(self, X):
        """(sum of f + extra, least distance to an end of an interval of the cell itself, energy alone)."""
        tot = []
        en = []
        marg = float("inf")
        for m, (i, j) in enumerate(self.idx):
            t = X[i][0] * X[j][0] + X[i][1] * X[j][1] + X[i][2] * X[j][2]
            f = 1.0 / math.sqrt(2.0 - 2.0 * t)
            en.append(f)
            e = 0.0
            for c in reversed(self.ex[m]):
                e = e * t + c
            tot.append(f + e)
            marg = min(marg, t - self.lo0[m], self.hi0[m] - t)
        return math.fsum(tot), marg, math.fsum(en)

    def make_fun(self, lam_lo, lam_hi, mu):
        idx, lo, hi, ex, dex, N = self.idx, self.lo, self.hi, self.ex, self.dex, self.N

        def fun(y):
            X, nr = self.unpack(y)
            gx = [[0.0, 0.0, 0.0] for _ in range(N)]
            val = 0.0
            for m, (i, j) in enumerate(idx):
                xi, xj = X[i], X[j]
                t = xi[0] * xj[0] + xi[1] * xj[1] + xi[2] * xj[2]
                d2 = 2.0 - 2.0 * t
                if d2 < 1e-12:
                    d2 = 1e-12
                f = 1.0 / math.sqrt(d2)
                val += f
                dt = f * f * f
                if ex[m]:
                    e = 0.0
                    for c in reversed(ex[m]):
                        e = e * t + c
                    val += e
                    de = 0.0
                    for c in reversed(dex[m]):
                        de = de * t + c
                    dt += de
                c1 = lo[m] - t + lam_lo[m] / mu
                if c1 > 0:
                    val += 0.5 * mu * c1 * c1
                    dt -= mu * c1
                c2 = t - hi[m] + lam_hi[m] / mu
                if c2 > 0:
                    val += 0.5 * mu * c2 * c2
                    dt += mu * c2
                gi, gj = gx[i], gx[j]
                gi[0] += dt * xj[0]
                gi[1] += dt * xj[1]
                gi[2] += dt * xj[2]
                gj[0] += dt * xi[0]
                gj[1] += dt * xi[1]
                gj[2] += dt * xi[2]
            g = []
            for i in range(N):
                xi, gi = X[i], gx[i]
                r = gi[0] * xi[0] + gi[1] * xi[1] + gi[2] * xi[2]
                n = nr[i]
                g.extend(((gi[0] - r * xi[0]) / n, (gi[1] - r * xi[1]) / n, (gi[2] - r * xi[2]) / n))
            return val, g
        return fun

    def feasible_start(self, X0, weight=1e-3, mu=1e3, maxit=600):
        """Phase 1: mostly the violation of the intervals (the value enters with a small weight, to keep points apart)."""
        base = self.make_fun([0.0] * self.M, [0.0] * self.M, mu / weight)

        def fun(y):
            v, g = base(y)
            return weight * v, [weight * q for q in g]
        y, f, gn, nit = lbfgs(fun, [c for p in X0 for c in p], maxit=maxit, gtol=1e-9)
        X, _ = self.unpack(y)
        return [list(p) for p in X]

    def solve(self, X0, outer=14, inner=300, mu0=10.0, verbose=False):
        """Augmented Lagrangian.  Returns (X, value, margin to the true intervals, energy, max violation of the shrunk intervals)."""
        y = [c for p in X0 for c in p]
        lam_lo = [0.0] * self.M
        lam_hi = [0.0] * self.M
        mu = mu0
        viol = float("inf")
        for it in range(outer):
            fun = self.make_fun(lam_lo, lam_hi, mu)
            y, f, gn, nit = lbfgs(fun, y, maxit=inner, gtol=1e-10)
            X, nr = self.unpack(y)
            y = [c for p in X for c in p]                # renormalize
            viol = 0.0
            for m, (i, j) in enumerate(self.idx):
                t = X[i][0] * X[j][0] + X[i][1] * X[j][1] + X[i][2] * X[j][2]
                c1 = self.lo[m] - t
                c2 = t - self.hi[m]
                viol = max(viol, c1, c2)
                lam_lo[m] = max(0.0, lam_lo[m] + mu * c1)
                lam_hi[m] = max(0.0, lam_hi[m] + mu * c2)
            if verbose:
                v, marg, en = self.value(X)
                print(f"    outer {it}: mu {mu:.0e}, L {f:.12f}, value {v:.12f}, |g| {gn:.1e}, iterations {nit}, violation {viol:+.2e}, margin {marg:+.2e}")
            if viol < 2e-10 and gn < 1e-8 and it >= 2:
                break
            if viol > 1e-10:
                mu = min(mu * 4.0, 1e8)
        v, marg, en = self.value(X)
        return X, v, marg, en, viol


def cell_from_cert(obj, shrink=1e-9):
    from fractions import Fraction
    sizes = obj["class_sizes"]
    cls = [a for a, n in enumerate(sizes) for _ in range(n)]
    pairs = {}
    for rec in obj["pairs"]:
        pairs[(rec["a"], rec["b"])] = (float(Fraction(rec["lo"])), float(Fraction(rec["hi"])),
                                       [float(Fraction(x)) for x in rec.get("extra", [])])
    return Cell(cls, pairs, shrink)


def cell_from_cfg(cfg, shrink=1e-9, with_extra=True):
    from fractions import Fraction
    sizes = cfg["class_sizes"]
    cls = [a for a, n in enumerate(sizes) for _ in range(n)]
    pairs = {}
    ex = cfg.get("pair_extra", {}) if with_extra else {}
    for k, (lo, hi) in cfg["pair_bounds"].items():
        a, b = sorted(int(q) for q in k.split(","))
        pairs[(a, b)] = (float(Fraction(lo)), float(Fraction(hi)), [float(x) for x in ex.get(k, [])])
    return Cell(cls, pairs, shrink)


def random_points(N, rng):
    out = []
    while len(out) < N:
        p = [rng.gauss(0, 1) for _ in range(3)]
        n = math.sqrt(sum(q * q for q in p))
        if n > 1e-6:
            out.append([q / n for q in p])
    return out


def free_minimum(N, rng, tries=20):
    """The least energy found from random starts without any cell (for N = 16 the known least energy is 92.911655302545)."""
    cell = Cell([0] * N, {(0, 0): (-2.0, 2.0, [])}, 0.0)
    best = None
    for _ in range(tries):
        fun = cell.make_fun([0.0] * cell.M, [0.0] * cell.M, 1.0)
        y, f, gn, nit = lbfgs(fun, [c for p in random_points(N, rng) for c in p], maxit=3000, gtol=1e-12)
        X, _ = cell.unpack(y)
        if best is None or f < best[0]:
            best = (f, X, gn)
    return best
