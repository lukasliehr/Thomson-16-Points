"""HYBRID three-point bound on a typed cell with sampled conditions: the kernels of the typed model of the enumeration
(features per class of the endpoint, low degree) and the kernels of the untyped bound (one feature for all endpoints,
high degree) in ONE PSD matrix per root and harmonic.  Floating point; evidence, not a certificate.

Why.  On the cells that the enumeration keeps for nothing (least energy 0.1 to 0.3 above E*) both bounds stop just
below E*, for different reasons.  The typed bound of degree 4 or 6 (src/tby.py) knows the labelled points one by one but
treats the free points like the linear-programming bound (E* - 0.09 for 16 free points).  The bound of tq.py has kernels
of degree 10 that bring the free points to E* - 0.02, but its kernels do not distinguish the endpoints.

Features of the rooted forms.  Root x of class a, harmonic k, endpoint y of class c with u = <x, y> and tangent
direction zeta (|zeta|^2 = 1 - u^2):   phi(y) zeta(y)^k   with phi one of
    "g"        1                         (k = 0 only)
    (b, i)     [c = b] T_i(u)            for the classes b that can be endpoints, i = 0..d-k  (k = 0: i = 1..d)
    (*, i)     T_i(u)                    for i = d-k+1..K-k   (k > d: i = 0..K-k)
For a PSD matrix F over these features  sum_{y, z} sum_{f, f'} F[f, f'] phi_f(y) phi_f'(z) Re(zeta(y)^k conj zeta(z)^k) >= 0
(y, z over all points; Re(zeta_y^k conj zeta_z^k) = Q_k(u, v, t)).  Everything else is the model of tq2.py with
share="full" (shares and a constant per triple type, two-point terms with class matrices).

d = 2: the features of the typed bound of degree 4;  d = 3: those of degree 6.
"""
import itertools
import math
from collections import Counter

import numpy as np

from tq import ESTAR, SQ2, Qk, cheb, fpot, gram, legendre, slots  # noqa: F401
import tq2


class TQ3(tq2.TQ):
    def __init__(self, sizes, pair_iv, K=10, d=2, L=16, dh=6, cap=2.0, ref=ESTAR):
        self.sizes = [int(s) for s in sizes]
        self.nc = len(self.sizes)
        self.N = sum(self.sizes)
        self.K, self.d, self.L, self.dh, self.cap, self.ref = K, d, L, dh, cap, ref
        self.iv = {tuple(p): (float(a), float(b)) for p, (a, b) in pair_iv.items()}
        self.groups = list(range(self.nc))
        self.ngr = self.nc
        self.Kg = [K] * self.ngr
        nc = self.nc
        self.T, self.nT = [], {}
        for T in itertools.combinations_with_replacement(range(nc), 3):
            cnt = Counter(T)
            if all(self.sizes[c] >= n for c, n in cnt.items()):
                self.T.append(T)
                self.nT[T] = math.prod(math.comb(self.sizes[c], n) for c, n in cnt.items())
        self.P = [(a, b) for a in range(nc) for b in range(a, nc) if a != b or self.sizes[a] >= 2]
        self.sc, self.W = {}, {p: {} for p in self.P}
        for T in self.T:
            for p in set(slots(T)):
                rest = list(T)
                rest.remove(p[0])
                rest.remove(p[1])
                c = rest[0]
                mult = self.sizes[c] - (p[0] == c) - (p[1] == c)
                self.sc[(p, T)] = T
                self.W[p][T] = self.W[p].get(T, 0) + mult
        self.res = {p: max(self.W[p].items(), key=lambda x: (x[1], str(x[0])))[0] for p in self.P}
        # features
        self.feat = {}
        for a in range(nc):
            ends = [b for b in range(nc) if b != a or self.sizes[a] >= 2]
            for k in range(K + 1):
                F = []
                if k == 0:
                    F.append(("g", 0))
                if k <= d:
                    for b in ends:
                        F += [(b, i) for i in range(1 if k == 0 else 0, d - k + 1)]
                    F += [("*", i) for i in range(d - k + 1, K - k + 1)]
                else:
                    F += [("*", i) for i in range(0, K - k + 1)]
                self.feat[(a, k)] = F
        off = 0
        self.ic = {}
        for T in self.T:
            self.ic[T] = off
            off += 1
        self._iu = {}
        self.iF = {}
        for a in range(nc):
            for k in range(K + 1):
                n = len(self.feat[(a, k)])
                self.iF[(a, k)] = off
                off += n * (n + 1) // 2
                if n not in self._iu:
                    self._iu[n] = (np.array([i for j in range(n) for i in range(j + 1)], dtype=int),
                                   np.array([j for j in range(n) for i in range(j + 1)], dtype=int))
        if nc not in self._iu:
            self._iu[nc] = (np.array([i for j in range(nc) for i in range(j + 1)], dtype=int),
                            np.array([j for j in range(nc) for i in range(j + 1)], dtype=int))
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

    def psd_blocks(self):
        out = [(self.iF[(a, k)], len(self.feat[(a, k)])) for a in range(self.nc) for k in range(self.K + 1) if self.feat[(a, k)]]
        return out + [(self.iZ[k], self.nc) for k in range(1, self.L + 1)]

    def fvals(self, a, k, c, w):
        """Values of the features of (root class a, harmonic k) at endpoints of class c with inner products w: (npts, n)."""
        Tm = cheb(w, self.K)
        F = self.feat[(a, k)]
        out = np.zeros((len(w), len(F)))
        for idx, (b, i) in enumerate(F):
            if b == "g":
                out[:, idx] = 1.0
            elif b == "*" or b == c:
                out[:, idx] = Tm[i]
        return out

    def rvals(self, a):
        """Values of the features of (root class a, harmonic 0) at the root itself."""
        F = self.feat[(a, 0)]
        return np.array([1.0 if (b == "g" or b == "*" or b == a) else 0.0 for (b, i) in F])

    def objective(self):
        c = np.zeros(self.nvar)
        for T in self.T:
            c[self.ic[T]] = self.nT[T]
        for cl in range(self.nc):
            r = self.rvals(cl)
            B11 = self._svec(np.outer(r, r)[None])[0]
            o = self.iF[(cl, 0)]
            c[o:o + len(B11)] -= self.sizes[cl] * B11
        nc = self.nc
        for n in range(1, self.L + 1):
            for a in range(nc):
                c[self.iZ[n] + a * (a + 1) // 2 + a] -= 1.0
        return c

    def rows(self, T, u, v, t):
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
        # root, class and inner product of the first endpoint, of the second endpoint, inner product of the endpoints
        for (root, cy, p, cz, q, r) in ((c1, c2, u, c3, v, t), (c2, c1, u, c3, t, v), (c3, c1, v, c2, t, u)):
            Q = Qk(p, q, r, K)
            for k in range(K + 1):
                n = len(self.feat[(root, k)])
                if not n:
                    continue
                A, B = self.fvals(root, k, cy, p), self.fvals(root, k, cz, q)
                C = np.einsum("pa,pb,p->pab", A, B, Q[k])
                add(("F", root, k), n * (n + 1) // 2, -self._svec(C + np.transpose(C, (0, 2, 1))))
        for (p, w) in zip(slots(T), (u, v, t)):
            s = self.sc[(p, T)]
            R = self.res[p]
            if s != R:
                add(("h", p, s), self.dh, cheb(self._hat(p, w), self.dh)[1:].T)
                continue
            mR = self.W[p][R]
            b += fpot(w) / mR
            for (root, other) in ((p[0], p[1]), (p[1], p[0])):
                rv = self.rvals(root)
                for k in range(K + 1):
                    n = len(self.feat[(root, k)])
                    if not n:
                        continue
                    A = self.fvals(root, k, other, w)
                    C = np.einsum("pa,pb,p->pab", A, A, (1 - w * w) ** k)
                    if k == 0:
                        D = np.einsum("a,pb->pab", rv, A)
                        C = C + D + np.transpose(D, (0, 2, 1))
                    add(("F", root, k), n * (n + 1) // 2, -self._svec(C) / mR)
            for s2, w2 in self.W[p].items():
                if s2 != R:
                    add(("h", p, s2), self.dh, -(w2 / mR) * cheb(self._hat(p, w), self.dh)[1:].T)
            if self.L:
                Pl = legendre(w, self.L)
                a, bb = p
                sc = (2.0 / self.sizes[a]) if a == bb else SQ2 / math.sqrt(self.sizes[a] * self.sizes[bb])
                for n in range(1, self.L + 1):
                    add(("Z", n, a, bb), 1, (-(sc / mR) * Pl[n])[:, None])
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

    def check_identity(self, x, Y, cls):
        """As tq2.TQ.check_identity: E = bound + slack sum + kernel sum + zonal sum for a correct bookkeeping."""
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
        cl = np.array(cls)
        for r in range(Np):
            a = cls[r]
            uu = np.clip(G[r], -1, 1)
            U = np.repeat(uu, Np)
            V = np.tile(uu, Np)
            Q = Qk(U, V, G.ravel(), K)
            for k in range(K + 1):
                n = len(self.feat[(a, k)])
                if not n:
                    continue
                I, J = self._iu[n]
                o = self.iF[(a, k)]
                w = x[o:o + n * (n + 1) // 2].copy()
                w[I != J] /= SQ2
                F = np.zeros((n, n))
                F[I, J] = w
                F[J, I] = w
                # feature values of every point as an endpoint of the root r
                Phi = np.zeros((Np, n))
                for c in set(cls):
                    idx = np.where(cl == c)[0]
                    Phi[idx] = self.fvals(a, k, c, uu[idx])
                if k == 0:
                    Phi[r] = self.rvals(a)
                else:
                    Phi[r] = 0.0
                M = Phi @ F @ Phi.T
                ksum += float(np.sum(M * Q[k].reshape(Np, Np)))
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
            Pm = legendre(np.clip(G, -1, 1), n)[n]
            zsum += float(sum(Cm[cls[i], cls[j]] * Pm[i, j] for i in range(Np) for j in range(Np)))
        return E, bound, ssum, ksum, zsum
