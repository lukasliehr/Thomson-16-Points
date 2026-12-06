#!/usr/bin/env python3
"""Reviewer's test 11: a second, independent EXACT implementation of the number B of STATEMENT.md, Section 3.

    python3 rv_exact.py CERT [CERT ...]

Written from STATEMENT.md alone; it does not import check16.py and uses another route: all polynomials are kept in the
Chebyshev bases from the start (products by T_i T_j = (T_{i+j} + T_{|i-j|})/2), nothing is ever expanded in monomials.
Numbers are Python fractions.  Its B is then compared with the bound that check16.py computes (imported only at the very
end for that comparison): the two rational numbers must be EQUAL, and so must the four partial sums.
"""
import gzip
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import comb


def load(path):
    raw = open(path, "rb").read()
    return json.loads(gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw)


# ------------------------------------------------------------------ Chebyshev series in one variable: lists
def c1_add(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def c1_mul(a, b):
    if not a or not b:
        return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    h = x * y / 2
                    out[i + j] += h
                    out[abs(i - j)] += h
    return out


def c1_scale(a, s):
    return [x * s for x in a]


# ------------------------------------------------------------------ Chebyshev polynomials in three variables: dictionaries
def c3_add(p, q, s=1):
    for e, c in q.items():
        v = p.get(e, 0) + s * c
        if v:
            p[e] = v
        else:
            p.pop(e, None)
    return p


def c3_mul(p, q):
    out = {}
    for (a0, a1, a2), c1 in p.items():
        for (b0, b1, b2), c2 in q.items():
            c = c1 * c2
            # T_a T_b = (T_{a+b} + T_{|a-b|}) / 2 in every variable; a zero index gives the same term twice
            i0 = (a0 + b0,) if a0 == 0 or b0 == 0 else (a0 + b0, abs(a0 - b0))
            i1 = (a1 + b1,) if a1 == 0 or b1 == 0 else (a1 + b1, abs(a1 - b1))
            i2 = (a2 + b2,) if a2 == 0 or b2 == 0 else (a2 + b2, abs(a2 - b2))
            c = c / (len(i0) * len(i1) * len(i2))
            for x in i0:
                for y in i1:
                    for z in i2:
                        e = (x, y, z)
                        out[e] = out.get(e, 0) + c
    return {e: c for e, c in out.items() if c}


def axis(coefs, ax):
    out = {}
    for i, c in enumerate(coefs):
        if c:
            e = [0, 0, 0]
            e[ax] = i
            out[tuple(e)] = c
    return out


class Exact:
    def __init__(self, obj):
        self.sizes = obj["class_sizes"]
        self.C = len(self.sizes)
        self.pair = {}
        for p in obj["pairs"]:
            lo, hi = Fr(p["lo"]), Fr(p["hi"])
            self.pair[(p["a"], p["b"])] = dict(
                lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, extra=[Fr(x) for x in p.get("extra", [])],
                s0=Fr(p["s0"]), s1=Fr(p["s1"]),
                shares={int(c): [Fr(m, 2 ** v["e"]) for m in v["c"]] for c, v in p.get("shares", {}).items()},
                minor={k: self.gram(v) for k, v in p.get("minor", {}).items()})
        self.root = {}
        for r in obj.get("roots", []):
            self.root[(r["a"], r["k"])] = (r["feats"], self.gram(r["Y"]))
        self.kmax = max((k for _, k in self.root), default=-1)
        self.zon = {z["n"]: self.gram(z["V"]) for z in obj.get("zonal", [])}
        self.sos = {tuple(t["t"]): [(b["w"], b["deg"], self.gram(b["U"])) for b in t["blocks"]] for t in obj.get("triples", [])}
        self.edges = sorted(self.pair)
        self.types = [t for t in itertools.combinations_with_replacement(range(self.C), 3)
                      if all(t.count(i) <= self.sizes[i] for i in set(t))]

    @staticmethod
    def gram(o):
        """M M^T / 4^e as a matrix of fractions, for a dyadic factor M."""
        m = o["m"]
        den = 4 ** o["e"]
        n = len(m)
        G = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                G[i][j] = G[j][i] = Fr(sum(x * y for x, y in zip(m[i], m[j])), den)
        return G

    def edge(self, a, b):
        return (a, b) if a <= b else (b, a)

    def m(self, a, b, c):
        return self.sizes[c] - (1 if c == a else 0) - (1 if c == b else 0)

    # ---------------- step 1
    def feats(self, a, k, b):
        """[(index, Chebyshev degree)] of the features of the block (a, k) that are not zero at an endpoint of class b."""
        return [(j, 0 if f == ["g"] else f[1]) for j, f in enumerate(self.root[(a, k)][0]) if f == ["g"] or f[0] == b]

    def rooted(self, a, b, axb, c, axc, axt, lin):
        """S_a(b, c) as a Chebyshev polynomial; the endpoint of class b has the variable axb, that of class c axc, the pair of
        the two endpoints the variable axt."""
        U, V, T = lin[axb], lin[axc], lin[axt]
        one = {(0, 0, 0): Fr(1)}
        q1 = c3_add(dict(T), c3_mul(U, V), -1)
        w = c3_mul(c3_add(dict(one), c3_mul(U, U), -1), c3_add(dict(one), c3_mul(V, V), -1))
        Q = [one, q1]
        for k in range(2, self.kmax + 1):
            Q.append(c3_add({e: 2 * c for e, c in c3_mul(q1, Q[k - 1]).items()}, c3_mul(w, Q[k - 2]), -1))
        S = {}
        for k in range(self.kmax + 1):
            if (a, k) not in self.root:
                continue
            F = self.root[(a, k)][1]
            fb, fc = self.feats(a, k, b), self.feats(a, k, c)
            bil = {}
            for jb, ib in fb:
                for jc, ic in fc:
                    v = F[jb][jc]
                    if v:
                        e = [0, 0, 0]
                        e[axb] += ib                      # the two variables are different, so this is T_ib(.) T_ic(.)
                        e[axc] += ic
                        e = tuple(e)
                        bil[e] = bil.get(e, 0) + v
            bil = {e: v for e, v in bil.items() if v}
            if bil:
                c3_add(S, c3_mul(Q[k], bil))
        return S

    def PT(self, T):
        a, b, c = T
        prs = [self.pair[self.edge(a, b)], self.pair[self.edge(a, c)], self.pair[self.edge(b, c)]]
        lin = [axis([prs[q]["mid"], prs[q]["rad"]], q) for q in range(3)]
        P = {}
        for ax, third in ((0, c), (1, b), (2, a)):
            sh = prs[ax]["shares"].get(third)
            if sh:
                c3_add(P, axis(sh, ax))
        if self.kmax >= 0:
            c3_add(P, self.rooted(a, b, 0, c, 1, 2, lin), -2)        # root of class a: endpoints (a,b) -> x, (a,c) -> y; pair (b,c) -> z
            c3_add(P, self.rooted(b, a, 0, c, 2, 1, lin), -2)        # root of class b: endpoints (a,b) -> x, (b,c) -> z; pair (a,c) -> y
            c3_add(P, self.rooted(c, a, 1, b, 2, 0, lin), -2)        # root of class c: endpoints (a,c) -> y, (b,c) -> z; pair (a,b) -> x
        for w, deg, G in self.sos.get(T, []):
            basis = [(i, j, d - i - j) for d in range(deg + 1) for i in range(d + 1) for j in range(d - i + 1)]
            assert len(basis) == len(G)
            sig = {}
            for p, ep in enumerate(basis):
                for q, eq in enumerate(basis):
                    v = G[p][q]
                    if v:
                        c3_add(sig, c3_mul({ep: v}, {eq: Fr(1)}))
            if not sig:
                continue
            if w == "one":
                wp = {(0, 0, 0): Fr(1)}
            elif w == "det":
                u, v, t = lin
                wp = {(0, 0, 0): Fr(1)}
                c3_add(wp, {e: 2 * x for e, x in c3_mul(c3_mul(u, v), t).items()})
                for q in (u, v, t):
                    c3_add(wp, c3_mul(q, q), -1)
            else:
                e = [0, 0, 0]
                e[int(w[2])] = 1
                wp = {(0, 0, 0): Fr(1), tuple(e): Fr(1) if w[:2] == "lo" else Fr(-1)}
            c3_add(P, c3_mul(wp, sig), -1)
        c0 = P.get((0, 0, 0), Fr(0))
        l1 = sum((abs(v) for e, v in P.items() if e != (0, 0, 0)), Fr(0))
        return c0 - l1, l1

    # ---------------- steps 4 and 5
    def K(self, a, b):
        pr = self.pair[(a, b)]
        t = [pr["mid"], pr["rad"]]                       # the inner product as a Chebyshev series in the box coordinate
        K = []
        for c, sh in pr["shares"].items():
            K = c1_add(K, c1_scale(sh, self.m(a, b, c)))
        w1 = c1_add([Fr(1)], c1_mul(t, t), -1)
        for root, other in ((a, b), (b, a)):
            wk = [Fr(1)]
            for k in range(self.kmax + 1):
                if (root, k) in self.root:
                    F = self.root[(root, k)][1]
                    fo = self.feats(root, k, other)
                    quad = []
                    for j1, i1 in fo:
                        for j2, i2 in fo:
                            v = F[j1][j2]
                            if v:
                                term = [Fr(0)] * (i1 + i2 + 1)
                                term[i1 + i2] += v / 2
                                term[abs(i1 - i2)] += v / 2
                                quad = c1_add(quad, term)
                    K = c1_add(K, c1_mul(wk, quad))
                    if k == 0:
                        gs = [j for j, f in enumerate(self.root[(root, 0)][0]) if f == ["g"]]
                        for j, i in fo:
                            v = sum(F[g][j] for g in gs)
                            if v:
                                K = c1_add(K, [Fr(0)] * i + [2 * v])
                wk = c1_mul(wk, w1)
        if pr["extra"]:
            tp = [Fr(1)]
            for e in pr["extra"]:
                K = c1_add(K, c1_scale(tp, e), -1)
                tp = c1_mul(tp, t)
        if self.zon:
            L = max(self.zon)
            P = [[Fr(1)], list(t)]
            for n in range(1, L):
                P.append(c1_scale(c1_add(c1_scale(c1_mul(t, P[n]), 2 * n + 1), c1_scale(P[n - 1], n), -1), Fr(1, n + 1)))
            for n, Cn in self.zon.items():
                if Cn[a][b]:
                    K = c1_add(K, c1_scale(P[n], 2 * Cn[a][b]))
        return K

    def eps(self, a, b):
        pr = self.pair[(a, b)]
        s0, s1, lo, hi = pr["s0"], pr["s1"], pr["lo"], pr["hi"]
        assert 0 < s0 < s1 and s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo
        s = [(s0 + s1) / 2, (s1 - s0) / 2]               # s as a Chebyshev series in xi
        tt = c1_add([Fr(1)], c1_scale(c1_mul(s, s), Fr(1, 2)), -1)            # t = 1 - s^2 / 2
        x = c1_scale(c1_add(c1_scale(tt, 2), [lo + hi], -1), 1 / (hi - lo))  # the box coordinate as a series in xi
        K = self.K(a, b)
        # sum_j K_j T_j(x(xi)) by the recurrence T_{j+1} = 2 x T_j - T_{j-1}
        Kxi = []
        Tm, Tc = None, [Fr(1)]
        for j, kj in enumerate(K):
            if j == 1:
                Tm, Tc = Tc, list(x)
            elif j > 1:
                Tm, Tc = Tc, c1_add(c1_scale(c1_mul(x, Tc), 2), Tm, -1)
            if kj:
                Kxi = c1_add(Kxi, c1_scale(Tc, kj))
        r = c1_add([Fr(1)], c1_mul(s, Kxi), -1)
        for key, sign in (("lo", 1), ("hi", -1)):
            G = pr["minor"].get(key)
            if not G:
                continue
            sig = []
            for i in range(len(G)):
                for j in range(len(G)):
                    v = G[i][j]
                    if v:
                        term = [Fr(0)] * (i + j + 1)
                        term[i + j] += v / 2
                        term[abs(i - j)] += v / 2
                        sig = c1_add(sig, term)
            r = c1_add(r, c1_mul([Fr(1), Fr(sign)], sig), -1)
        rmin = r[0] - sum((abs(v) for v in r[1:]), Fr(0))
        return (-rmin / s0 if rmin < 0 else Fr(0))

    # ---------------- step 6
    def bound(self, log=None):
        tsum = l1sum = Fr(0)
        for n, T in enumerate(self.types):
            cT, l1 = self.PT(T)
            NT = 1
            for c in set(T):
                NT *= comb(self.sizes[c], T.count(c))
            tsum += NT * cT
            l1sum += NT * l1
            if log and (n + 1) % 100 == 0:
                log(f"    {n + 1} of {len(self.types)} triple types")
        rsum = Fr(0)
        for (a, k), (feats, F) in self.root.items():
            if k == 0:
                gs = [j for j, f in enumerate(feats) if f == ["g"]]
                rsum += self.sizes[a] * sum(F[g][h] for g in gs for h in gs)
        zsum = sum((self.sizes[a] * Cn[a][a] for Cn in self.zon.values() for a in range(self.C)), Fr(0))
        msum = Fr(0)
        for (a, b) in self.edges:
            nab = self.sizes[a] * (self.sizes[a] - 1) // 2 if a == b else self.sizes[a] * self.sizes[b]
            msum += nab * self.eps(a, b)
        return dict(bound=tsum - rsum - zsum - msum, triple_sum=tsum, root_sum=rsum, zonal_sum=zsum, minor_sum=msum, triple_l1=l1sum)


def main():
    bad = 0
    for path in sys.argv[1:]:
        t0 = time.time()
        obj = load(path)
        mine = Exact(obj).bound(log=lambda s: print(s, f"[{time.time() - t0:.0f} s]", flush=True))
        t1 = time.time()
        # only now the checker
        sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        import check16
        res = check16.verify(check16.Cert(obj))
        same = {k: check16.as_fraction(res[k]) == mine[k] for k in mine}
        ok = all(same.values())
        bad += not ok
        print(f"{os.path.basename(path)}: B of the second implementation = {float(mine['bound']):.15f} ({t1 - t0:.0f} s); check16.py: {float(check16.as_fraction(res['bound'])):.15f}; "
              f"equal as rational numbers: {same}  {'ok' if ok else 'FAILED (difference of the bounds %.3e)' % float(mine['bound'] - check16.as_fraction(res['bound']))}", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
