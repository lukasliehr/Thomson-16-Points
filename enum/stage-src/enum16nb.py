"""Sub-pattern tests of enum16.py for many patterns at once (numba).  A store of excluded patterns, and for a pattern P:
is one of the stored patterns a sub-pattern of P?  Same definition as enum16.embeds; `selftest` compares the two.
Floating point study; nothing here is a proof.
"""
import numpy as np
from numba import njit

import enum16 as e

MAXN = 16


@njit(cache=True)
def _pc(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


@njit(cache=True)
def _embed(m, adjM, clM, degM, order, n, adjP, clP, degP, t0, img):
    """Backtracking; img[order[s]] is set for s < t0."""
    if t0 >= m:
        return True
    cur = np.zeros(MAXN + 1, np.int64)
    t = t0
    while t >= t0:
        i = order[t]
        used = 0
        req = 0
        for s in range(t):
            j = order[s]
            bj = 1 << img[j]
            used |= bj
            if (adjM[i] >> j) & 1:
                req |= bj
        ci = (clM >> i) & 1
        u = cur[t]
        found = False
        while u < n:
            if ((used >> u) & 1) == 0 and (adjP[u] & used) == req:
                if ci:
                    ok = ((clP >> u) & 1) == 1 and degP[u] == degM[i]
                else:
                    ok = degP[u] >= degM[i] and (n - 1 - degP[u]) >= (m - 1 - degM[i])
                if ok:
                    found = True
                    break
            u += 1
        if found:
            img[i] = u
            cur[t] = u + 1
            if t == m - 1:
                return True
            t += 1
            cur[t] = 0
        else:
            t -= 1
    return False


@njit(cache=True)
def first_cover(n, adjP, clP, f, mode, start, nB, Bn, Bne, Bcl, Bdead, Badj, Bdeg, Bord):
    """Index of the first stored pattern b >= start that is a sub-pattern of P = (n, adjP, clP), or -1.
    f >= 0: only maps that send a point of the stored pattern to f; mode 0: a point that is not closed (f is the new
    point of an extension), mode 1: a closed point (f is the point that was closed last), mode 2: any point."""
    degP = np.zeros(MAXN, np.int64)
    neP = 0
    for u in range(n):
        degP[u] = _pc(adjP[u])
        neP += degP[u]
    neP //= 2
    nclP = _pc(clP)
    img = np.zeros(MAXN, np.int64)
    for b in range(start, nB):
        if Bdead[b]:
            continue
        m = Bn[b]
        if m > n or Bne[b] > neP or m * (m - 1) // 2 - Bne[b] > n * (n - 1) // 2 - neP:
            continue
        clM = Bcl[b]
        if _pc(clM) > nclP:
            continue
        if f < 0:
            if _embed(m, Badj[b], clM, Bdeg[b], Bord[b, 0], n, adjP, clP, degP, 0, img):
                return b
        else:
            for r in range(m):
                cr = (clM >> r) & 1
                if (mode == 0 and cr == 1) or (mode == 1 and cr == 0):
                    continue
                if cr:
                    if ((clP >> f) & 1) == 0 or degP[f] != Bdeg[b, r]:
                        continue
                else:
                    if degP[f] < Bdeg[b, r] or (n - 1 - degP[f]) < (m - 1 - Bdeg[b, r]):
                        continue
                img[r] = f
                if _embed(m, Badj[b], clM, Bdeg[b], Bord[b, r], n, adjP, clP, degP, 1, img):
                    return b
    return -1


@njit(cache=True)
def ext_uncovered(n, adj, cl, v, nB, Bn, Bne, Bcl, Bdead, Badj, Bdeg, Bord, out, outb):
    """All extensions of the state (n, adj, cl, current point v) by a new point n in contact with S (v in S, S without
    closed points): out[q] = S for the extensions that contain no stored pattern, outb = number of extensions that do.
    Returns the number of sets written."""
    adjP = np.zeros(MAXN, np.int64)
    full = (1 << n) - 1
    if v < 0:
        for i in range(n):
            adjP[i] = adj[i]
        adjP[n] = 0
        if first_cover(n + 1, adjP, cl, n, 0, 0, nB, Bn, Bne, Bcl, Bdead, Badj, Bdeg, Bord) < 0:
            out[0] = 0
            return 1
        outb[0] += 1
        return 0
    others = full & ~cl & ~(1 << v)
    T = others
    q = 0
    while True:
        S = T | (1 << v)
        for i in range(n):
            adjP[i] = adj[i] | (((S >> i) & 1) << n)
        adjP[n] = S
        if first_cover(n + 1, adjP, cl, n, 0, 0, nB, Bn, Bne, Bcl, Bdead, Badj, Bdeg, Bord) < 0:
            out[q] = S
            q += 1
        else:
            outb[0] += 1
        if T == 0:
            break
        T = (T - 1) & others
    return q


class Store:
    """Excluded patterns, in the order in which they were found."""

    def __init__(self, cap=1024):
        self.n = 0
        self._alloc(cap)
        self.keys = []
        self.index = {}

    def _alloc(self, cap):
        new = (np.zeros(cap, np.int64), np.zeros(cap, np.int64), np.zeros(cap, np.int64), np.zeros(cap, np.int64),
               np.zeros((cap, MAXN), np.int64), np.zeros((cap, MAXN), np.int64), np.zeros((cap, MAXN, MAXN), np.int64))
        if self.n:
            for a, o in zip(new, self._arr):
                a[:self.n] = o[:self.n]
        self._arr = new
        self.Bn, self.Bne, self.Bcl, self.Bdead, self.Badj, self.Bdeg, self.Bord = new
        self.cap = cap

    def add(self, key):
        """Add the pattern with the canonical key `key`; returns its index."""
        if key in self.index:
            return self.index[key]
        if self.n == self.cap:
            self._alloc(2 * self.cap)
        n, adj, closed = e.pat_of_key(key)
        b = self.n
        self.Bn[b] = n
        self.Bne[b] = sum(e.popcount(a) for a in adj) // 2
        self.Bcl[b] = closed
        for i in range(n):
            self.Badj[b, i] = adj[i]
            self.Bdeg[b, i] = e.popcount(adj[i])
            self.Bord[b, i, :n] = e.match_order(n, adj, i)
        self.keys.append(key)
        self.index[key] = b
        self.n += 1
        return b

    def kill(self, key):
        b = self.index.get(key)
        if b is not None:
            self.Bdead[b] = 1

    def args(self):
        return (self.n, self.Bn, self.Bne, self.Bcl, self.Bdead, self.Badj, self.Bdeg, self.Bord)

    def cover(self, n, adj, closed, f=-1, mode=2, start=0):
        a = np.zeros(MAXN, np.int64)
        a[:n] = adj
        return int(first_cover(n, a, closed, f, mode, start, *self.args()))

    def ext_uncovered(self, st):
        n, adj, closed, v, root = st
        a = np.zeros(MAXN, np.int64)
        a[:n] = adj
        o = popcount_open(n, closed)
        out = np.zeros(1 << max(o - 1, 0) if v >= 0 else 1, np.int64)
        outb = np.zeros(1, np.int64)
        q = ext_uncovered(n, a, closed, v, *self.args(), out, outb)
        return [int(x) for x in out[:q]], int(outb[0])


def popcount_open(n, closed):
    return n - e.popcount(closed & ((1 << n) - 1))


def embeds_pair(m, adjM, clM, n, adjP, clP):
    """Is M a sub-pattern of P?  (numba, one pair)"""
    s = Store(1)
    a = np.zeros(MAXN, np.int64)
    a[:m] = adjM
    s.Bn[0] = m
    s.Bne[0] = sum(e.popcount(x) for x in adjM) // 2
    s.Bcl[0] = clM
    for i in range(m):
        s.Badj[0, i] = adjM[i]
        s.Bdeg[0, i] = e.popcount(adjM[i])
        s.Bord[0, i, :m] = e.match_order(m, adjM, i)
    s.n = 1
    return s.cover(n, adjP, clP) == 0


def selftest(seed=0, rounds=3000):
    import random
    rng = random.Random(seed)

    def rand_graph(n, p):
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        return adj
    nt = nr = 0
    for _ in range(rounds):
        n = rng.randint(2, 9)
        m = rng.randint(1, n)
        adjP = rand_graph(n, rng.choice([0.3, 0.5]))
        clP = rng.getrandbits(n) & rng.getrandbits(n)
        if rng.random() < 0.6:
            U = rng.sample(range(n), m)
            _, adjM, clM = e.sub(n, adjP, clP, U)
            if rng.random() < 0.5:
                clM &= rng.getrandbits(m)
        else:
            adjM = rand_graph(m, 0.4)
            clM = rng.getrandbits(m) & rng.getrandbits(m)
        ref = e.embeds(m, adjM, clM, n, adjP, clP)
        assert embeds_pair(m, adjM, clM, n, adjP, clP) == ref
        nt += ref
        # rooted: every root pair
        key = e.pkey(m, adjM, clM)
        st = Store(2)
        st.add(key)
        mm, aM, cM = e.pat_of_key(key)
        for f in range(n):
            for mode in (0, 1, 2):
                ref2 = any(e.embeds(mm, aM, cM, n, adjP, clP, (r, f)) for r in range(mm)
                           if mode == 2 or ((cM >> r) & 1) == mode)
                assert (st.cover(n, adjP, clP, f, mode) == 0) == ref2
                nr += ref2
    print(f"selftest: numba sub-pattern tests agree with the reference ({nt} of {rounds} pairs embed; {nr} rooted hits)")


if __name__ == "__main__":
    selftest()
