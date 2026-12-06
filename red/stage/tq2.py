"""Three-point bound of HIGH degree on a typed cell with sampled conditions: the model of tq.py with two more choices.
Floating point; evidence, not a certificate.  Solver: tqb.py (barrier method with decisions).

(1) A degree for every root group (Kg): the kernel of the free points can have degree 10 while the kernels of labelled
    roots have degree 6.  The unknowns of a kernel of degree K are 1/6 (K+1)(K+2)(K+3) numbers, so this is where the
    size of the program is decided.
(2) Share classes (share="grp"): the share of a pair in a triple depends on the pair type and on the GROUP of the third
    point only (labelled or free), not on the triple type.  With share="full" every triple type has its own shares, as
    in tq.py; that is 3 * (triple types) - (pair types) polynomials, most of the unknowns of a cell with 12 labelled
    points.

The statement (proof as in tq.py: add the conditions over all triples of points; the shares of a pair add up to phi_p;
the kernel sums and the two-point sums are nonnegative):

  classes c with sizes m_c (labelled points: classes of one point; the free points: one class), an interval I_p for
  every pair type p; for every root group g and j = 0..Kg[g] a PSD matrix F[g][j] of order Kg[g] - j + 1,
      S_g(u, v, t) = sum_j sum_{a,b} F[g][j][a, b] T_a(u) T_b(v) Q_j(u, v, t);
  PSD matrices Ct[n] over the classes (n = 1..L); for every pair type p and every share class s of p a polynomial
  h[p, s] without constant term (one share class of p, the residual one, is what the others leave of
      phi_p(w) = f(w) - S2_g(a)(w) - S2_g(b)(w) - 2 sum_n C[n][a, b] P_n(w),   S2_g(w) = 2 S_g(1, w, w) + S_g(w, w, 1));
  a constant c_T for every triple type.  If for every triple type T = (c1, c2, c3) and all (u, v, t) in its box with a
  PSD Gram matrix
      h[p1, s(p1, T)](u) + h[p2, s(p2, T)](v) + h[p3, s(p3, T)](t) - 2 [S_g1(u, v, t) + S_g2(u, t, v) + S_g3(v, t, u)] >= c_T,
  then   E  >=  sum_T n_T c_T  -  sum_x S_g(x)(1, 1, 1)  -  sum_n trace Ct[n]   on the cell.
"""
import itertools
import math
from collections import Counter

import numpy as np

from tq import ESTAR, SQ2, Qk, cheb, fpot, gram, legendre, slots, cell_of_key  # noqa: F401


class TQ:
    def __init__(self, sizes, pair_iv, K=10, L=16, dh=6, groups=None, cap=2.0, ref=ESTAR, Kg=None, share="full", sgroups=None):
        """sizes: class sizes; pair_iv: {(a, b): (lo, hi)} for a <= b; groups[c]: root group of class c (default: every
        class its own group); Kg[g]: degree of the kernel of root group g (default K for all); share: "full" or "grp";
        sgroups[c]: share group of class c for share="grp" (default: 0 for classes of one point, 1 for the others)."""
        self.sizes = [int(s) for s in sizes]
        self.nc = len(self.sizes)
        self.N = sum(self.sizes)
        self.L, self.dh, self.cap, self.ref = L, dh, cap, ref
        self.iv = {tuple(p): (float(a), float(b)) for p, (a, b) in pair_iv.items()}
        self.groups = list(groups) if groups is not None else list(range(self.nc))
        self.ngr = max(self.groups) + 1
        self.Kg = list(Kg) if Kg is not None else [K] * self.ngr
        assert len(self.Kg) == self.ngr
        self.K = max(self.Kg)
        self.sgroups = list(sgroups) if sgroups is not None else [0 if s == 1 else 1 for s in self.sizes]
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
        # share classes: sc[(p, T)], their weights W[p][s] = number of triples of the class that contain a given pair
        self.sc, self.W = {}, {p: {} for p in self.P}
        for T in self.T:
            for p in set(slots(T)):
                rest = list(T)
                rest.remove(p[0])
                rest.remove(p[1])
                c = rest[0]
                mult = self.sizes[c] - (p[0] == c) - (p[1] == c)
                assert mult > 0
                s = T if share == "full" else self.sgroups[c]
                self.sc[(p, T)] = s
                self.W[p][s] = self.W[p].get(s, 0) + mult
        self.res = {p: max(self.W[p].items(), key=lambda x: (x[1], str(x[0])))[0] for p in self.P}
        # layout of the unknowns
        off = 0
        self.ic = {}
        for T in self.T:
            self.ic[T] = off
            off += 1
        self._iu = {}
        for n in set(range(1, self.K + 2)) | {nc}:
            I = np.array([i for j in range(n) for i in range(j + 1)], dtype=int)
            J = np.array([j for j in range(n) for i in range(j + 1)], dtype=int)
            self._iu[n] = (I, J)
        self.iF = {}
        for g in range(self.ngr):
            for j in range(self.Kg[g] + 1):
                n = self.Kg[g] - j + 1
                self.iF[(g, j)] = off
                off += n * (n + 1) // 2
        self.ih = {}
        for p in self.P:
            for s in self.W[p]:
                if s != self.res[p]:
                    self.ih[(p, s)] = off
                    off += dh
        self.iZ = {}
        for n in range(1, L + 1):
            self.iZ[n] = off
            off += nc * (nc + 1) // 2
        self.nvar = off
        self.B1 = cheb(np.ones(1), self.K)[:, 0]

    def psd_blocks(self):
        """(offset, order) of every PSD block."""
        out = [(self.iF[(g, j)], self.Kg[g] - j + 1) for g in range(self.ngr) for j in range(self.Kg[g] + 1)]
        return out + [(self.iZ[k], self.nc) for k in range(1, self.L + 1)]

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
        for cl in range(self.nc):
            g = self.groups[cl]
            n = self.Kg[g] + 1
            B11 = self._svec(np.outer(self.B1[:n], self.B1[:n])[None])[0]
            o = self.iF[(g, 0)]
            c[o:o + len(B11)] -= self.sizes[cl] * B11
        nc = self.nc
        for n in range(1, self.L + 1):
            for a in range(nc):
                c[self.iZ[n] + a * (a + 1) // 2 + a] -= 1.0
        return c

    # ------------------------------------------------------------------------------------------ rows
    def rows(self, T, u, v, t):
        """The condition of the triple type T at the points (u, v, t): slack = A x + b.  Returns (cols, vals, b)."""
        u, v, t = (np.asarray(z, dtype=float) for z in (u, v, t))
        npts = len(u)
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
            K = self.Kg[g]
            Bp, Bq, Q = cheb(p, K), cheb(q, K), Qk(p, q, r, K)
            for j in range(K + 1):
                n = K - j + 1
                C = np.einsum("ap,bp,p->pab", Bp[:n], Bq[:n], Q[j])
                add(("F", g, j), n * (n + 1) // 2, -self._svec(C + np.transpose(C, (0, 2, 1))))
        for (p, w) in zip(slots(T), (u, v, t)):
            s = self.sc[(p, T)]
            R = self.res[p]
            if s != R:
                add(("h", p, s), self.dh, cheb(self._hat(p, w), self.dh)[1:].T)
                continue
            mR = self.W[p][R]
            b += fpot(w) / mR
            for cl in p:
                g = self.groups[cl]
                K = self.Kg[g]
                Bw = cheb(w, K)
                for j in range(K + 1):
                    n = K - j + 1
                    C = np.einsum("ap,bp,p->pab", Bw[:n], Bw[:n], (1 - w * w) ** j)
                    if j == 0:
                        D = np.einsum("a,bp->pab", self.B1[:n], Bw[:n])
                        C = C + D + np.transpose(D, (0, 2, 1))
                    add(("F", g, j), n * (n + 1) // 2, -self._svec(C) / mR)
            for s2, w2 in self.W[p].items():
                if s2 != R:
                    add(("h", p, s2), self.dh, -(w2 / mR) * cheb(self._hat(p, w), self.dh)[1:].T)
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
            if lo[0] > hi[1] + hi[2] or lo[1] > hi[0] + hi[2] or lo[2] > hi[0] + hi[1] or sum(lo) > 2 * math.pi:
                out.append(T)
        return out

    def slack(self, T, p, x):
        out = np.empty(len(p))
        for i in range(0, len(p), 4000):
            q = p[i:i + 4000]
            cols, vals, b = self.rows(T, q[:, 0], q[:, 1], q[:, 2])
            out[i:i + 4000] = vals @ x[cols] + b
        return out

    # ------------------------------------------------------------------------------------------ check
    def check_identity(self, x, Y, cls):
        """Y: (N, 3) unit vectors, cls[i]: class of point i.  Returns (E, bound, slack sum, kernel sum, zonal sum): for a
        correct bookkeeping E = bound + slack sum + kernel sum + zonal sum (the last two are the nonnegative sums of the
        head, the zonal one including the trace; the slack sum runs over all triples of points)."""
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
        for r in range(Np):
            g = self.groups[cls[r]]
            K = self.Kg[g]
            u = np.repeat(G[r], Np)
            v = np.tile(G[r], Np)
            t = G.ravel()
            Bu, Bv, Q = cheb(np.clip(u, -1, 1), K), cheb(np.clip(v, -1, 1), K), Qk(u, v, t, K)
            for j in range(K + 1):
                n = K - j + 1
                I, J = self._iu[n]
                o = self.iF[(g, j)]
                w = x[o:o + n * (n + 1) // 2].copy()
                w[I != J] /= SQ2
                F = np.zeros((n, n))
                F[I, J] = w
                F[J, I] = w
                ksum += float(np.einsum("ab,ap,bp,p->", F, Bu[:n], Bv[:n], Q[j]))
        zsum = 0.0
        nc = self.nc
        for n in range(1, self.L + 1):
            I, J = self._iu[nc]
            w = x[self.iZ[n]:self.iZ[n] + nc * (nc + 1) // 2].copy()
            w[I != J] /= SQ2
            Ct = np.zeros((nc, nc))
            Ct[I, J] = w
            Ct[J, I] = w
            Cm = Ct / np.sqrt(np.outer(self.sizes, self.sizes))
            P = legendre(np.clip(G, -1, 1), n)[n]
            zsum += float(sum(Cm[cls[i], cls[j]] * P[i, j] for i in range(Np) for j in range(Np)))
        return E, bound, ssum, ksum, zsum
