"""Reviewer's own combinatorial code for the review of the enumeration (REVIEW-enum.md).  Standard library only.
Nothing here imports the programs under review (src/enum16*.py): keys are only *parsed* (their format is plain text),
isomorphism is decided by an invariant plus an explicit search for a bijection, sub-patterns by an explicit search for
an injective map that is afterwards checked by a separate function.

Conventions.  A graph on n points: adj[i] = bit mask of the neighbours of i.  A pattern: (n, adj, closed mask).
A state: (n, adj, closed mask, v, root); v = -1 if every labelled point is closed.
Key format of the programs under review:  "<n>.<one digit per point>.<hex of the n*n adjacency bits, row 0 first>",
digit = 1 (closed) + 2 (current) + 4 (first point).
"""
import collections
import json


def popcount(x):
    return bin(x).count("1")


def bits(x):
    i = 0
    while x:
        if x & 1:
            yield i
        x >>= 1
        i += 1


def parse_key(key):
    a, b, c = key.split(".")
    n = int(a)
    cols = [int(ch) for ch in b]
    assert len(cols) == n, key
    x = int(c, 16)
    mask = (1 << n) - 1
    adj = [(x >> (n * (n - 1 - i))) & mask for i in range(n)]
    assert x >> (n * n) == 0, key
    for i in range(n):
        assert not (adj[i] >> i) & 1, key
        for j in range(n):
            assert ((adj[i] >> j) & 1) == ((adj[j] >> i) & 1), key
    return n, adj, cols


def state_of_key(k4):
    n, adj, cols = parse_key(k4)
    closed = sum(1 << i for i, c in enumerate(cols) if c & 1)
    cur = [i for i, c in enumerate(cols) if c & 2]
    roots = [i for i, c in enumerate(cols) if c & 4]
    assert len(cur) <= 1 and len(roots) == 1, k4
    v = cur[0] if cur else -1
    assert v < 0 or not (closed >> v) & 1, k4
    return n, adj, closed, v, roots[0]


def pattern_of_key(k2):
    n, adj, cols = parse_key(k2)
    assert all(c in (0, 1) for c in cols), k2
    return n, adj, sum(1 << i for i, c in enumerate(cols) if c & 1)


# ------------------------------------------------------------------ isomorphism of vertex-coloured graphs
def refine(n, adj, col):
    """Colour refinement.  Returns (rank, inv): rank[i] = final class of i, inv = an isomorphism invariant of the coloured
    graph.  Two coloured graphs with equal inv have comparable ranks (an isomorphism preserves rank)."""
    nb = [list(bits(adj[i])) for i in range(n)]
    c = list(col)
    inv = []
    while True:
        sig = [(c[i], tuple(sorted(c[j] for j in nb[i]))) for i in range(n)]
        table = sorted(set(sig))
        rank = {s: r for r, s in enumerate(table)}
        inv.append(tuple(sorted(sig)))
        stable = len(table) == len(set(c))
        c = [rank[s] for s in sig]
        if stable:
            return c, (n, tuple(inv))


def find_iso(n, adjA, rankA, adjB, rankB):
    """A bijection f (list) from A to B that preserves rank and adjacency, or None."""
    size = collections.Counter(rankA)
    if size != collections.Counter(rankB):
        return None
    byrank = collections.defaultdict(list)
    for u in range(n):
        byrank[rankB[u]].append(u)
    order = []
    placed = 0
    rest = set(range(n))
    while rest:                                             # small classes first, then many placed neighbours
        i = min(rest, key=lambda i: (size[rankA[i]], -popcount(adjA[i] & placed), i))
        order.append(i)
        placed |= 1 << i
        rest.remove(i)
    f = [-1] * n

    def rec(t, used):
        if t == n:
            return True
        i = order[t]
        need = 0
        for s in range(t):
            j = order[s]
            if (adjA[i] >> j) & 1:
                need |= 1 << f[j]
        for u in byrank[rankA[i]]:
            if (used >> u) & 1 or (adjB[u] & used) != need:
                continue
            f[i] = u
            if rec(t + 1, used | (1 << u)):
                return True
        f[i] = -1
        return False
    return list(f) if rec(0, 0) else None


def check_iso(n, adjA, colA, adjB, colB, f):
    assert sorted(f) == list(range(n))
    for i in range(n):
        assert colA[i] == colB[f[i]]
        for j in range(n):
            assert ((adjA[i] >> j) & 1) == ((adjB[f[i]] >> f[j]) & 1)
    return True


class Index:
    """Coloured graphs up to isomorphism, with a payload each."""

    def __init__(self):
        self.b = collections.defaultdict(list)
        self.count = 0
        self.dups = 0

    def add(self, n, adj, col, payload):
        rank, inv = refine(n, adj, col)
        for adjB, colB, rankB, pl in self.b[inv]:
            if find_iso(n, adj, rank, adjB, rankB) is not None:
                self.dups += 1
                return pl
        self.b[inv].append((list(adj), list(col), rank, payload))
        self.count += 1
        return None

    def get(self, n, adj, col):
        rank, inv = refine(n, adj, col)
        for adjB, colB, rankB, pl in self.b.get(inv, ()):
            f = find_iso(n, adj, rank, adjB, rankB)
            if f is not None:
                check_iso(n, adj, col, adjB, colB, f)
                return pl
        return None


def state_cols(n, closed, v, root):
    return [((closed >> u) & 1) | (2 if u == v else 0) | (4 if u == root else 0) for u in range(n)]


def nocur_cols(n, closed, root):
    return [((closed >> u) & 1) | (4 if u == root else 0) for u in range(n)]


def pat_cols(n, closed):
    return [(closed >> u) & 1 for u in range(n)]


# ------------------------------------------------------------------ sub-patterns
class Pat:
    """A pattern M with what the search needs."""
    __slots__ = ("m", "adj", "cl", "deg", "ne", "ncl", "cldeg", "order", "rec", "key", "maxdeg", "degsorted")

    def __init__(self, m, adj, cl, rec=None, key=None):
        self.m, self.adj, self.cl, self.rec, self.key = m, list(adj), cl, rec, key
        self.deg = [popcount(a) for a in adj]
        self.ne = sum(self.deg) // 2
        self.ncl = popcount(cl)
        self.cldeg = sorted(collections.Counter(self.deg[i] for i in bits(cl)).items())
        self.maxdeg = max(self.deg) if m else 0
        self.degsorted = sorted(self.deg, reverse=True)
        # order of assignment: closed points of large degree first, then points with many assigned neighbours
        order, placed, rest = [], 0, set(range(m))
        while rest:
            i = max(rest, key=lambda i: (popcount(adj[i] & placed), (cl >> i) & 1, self.deg[i], -i))
            order.append(i)
            placed |= 1 << i
            rest.remove(i)
        self.order = order


def embed(M, n, adjP, clP, degP=None, must=-1):
    """An injective map img (list, M -> P) that makes M a sub-pattern of P = (n, adjP, clP), or None.
    Sub-pattern: edges and non-edges are preserved; a closed point of M goes to a closed point of P all of whose
    neighbours in P are images.  must >= 0: only maps whose image contains the point `must` (an optimisation of the
    search for a witness; a witness is valid whatever the way it was found)."""
    m = M.m
    if m > n:
        return None
    if degP is None:
        degP = [popcount(a) for a in adjP]
    adjM, clM, degM, order = M.adj, M.cl, M.deg, M.order
    img = [-1] * m

    def rec(t, used):
        if t == m:
            return must < 0 or (used >> must) & 1 == 1
        i = order[t]
        need = 0
        for s in range(t):
            j = order[s]
            if (adjM[i] >> j) & 1:
                need |= 1 << img[j]
        ci = (clM >> i) & 1
        di = degM[i]
        for u in range(n):
            if (used >> u) & 1 or (adjP[u] & used) != need:
                continue
            if ci:
                if not (clP >> u) & 1 or degP[u] != di:
                    continue
            elif degP[u] < di:
                continue
            img[i] = u
            if rec(t + 1, used | (1 << u)):
                return True
        img[i] = -1
        return False
    return list(img) if rec(0, 0) else None


def check_embedding(M, n, adjP, clP, img):
    """Independent check of a witness: cell(P) is contained in cell(M) under the map img."""
    m = M.m
    assert len(img) == m and len(set(img)) == m and all(0 <= u < n for u in img)
    im = 0
    for u in img:
        im |= 1 << u
    for i in range(m):
        for j in range(m):
            if i != j:
                assert ((M.adj[i] >> j) & 1) == ((adjP[img[i]] >> img[j]) & 1), "edge / non-edge not preserved"
        if (M.cl >> i) & 1:
            assert (clP >> img[i]) & 1, "closed point of M on a point of P that is not closed"
            assert adjP[img[i]] & ~im == 0, "closed point of M has a neighbour in P outside the image"
    return True


class XStore:
    """The patterns with an excluding solve, searched with a move-to-front list (first hit wins)."""

    def __init__(self, pats):
        self.pats = sorted(pats, key=lambda M: (M.m, M.ne))
        self.hits = collections.Counter()
        self.tests = 0
        self.searches = 0

    def witness(self, n, adjP, clP, must=-1, datemax=None):
        """(M, img) for the first stored pattern that is a sub-pattern of P, or None."""
        self.searches += 1
        degP = [popcount(a) for a in adjP]
        neP = sum(degP) // 2
        nonP = n * (n - 1) // 2 - neP
        cldegP = collections.Counter(degP[u] for u in bits(clP))
        nclP = popcount(clP)
        maxdP = max(degP) if n else 0
        pats = self.pats
        for idx, M in enumerate(pats):
            m = M.m
            if m > n or M.ne > neP or M.ncl > nclP or M.maxdeg > maxdP or m * (m - 1) // 2 - M.ne > nonP:
                continue
            if datemax is not None and M.rec["date"] > datemax:
                continue
            ok = True
            for d, c in M.cldeg:
                if cldegP.get(d, 0) < c:
                    ok = False
                    break
            if not ok:
                continue
            self.tests += 1
            img = embed(M, n, adjP, clP, degP, must)
            if img is not None:
                check_embedding(M, n, adjP, clP, img)
                self.hits[M.key] += 1
                if idx > 8:                                 # move towards the front
                    j = idx // 2
                    pats.insert(j, pats.pop(idx))
                return M, img
        return None


def load_xstore(path, theta, degrees=(4, 6), zonal=12, datemax=None):
    """The excluding solves on record that the run under review would use: theta, zonal, degree 4 or 6, st == 'X'."""
    best = {}
    nrec = 0
    for line in open(path):
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("theta", "2/5") != theta or r.get("zonal") != zonal or r.get("D") not in degrees or "key" not in r:
            continue
        if str(r.get("tag", "")).startswith("deg") and r["D"] == degrees[0]:
            continue
        nrec += 1
        if r.get("st") != "X":
            continue
        if datemax is not None and r.get("date", "") > datemax:
            continue
        old = best.get(r["key"])
        if old is None or r["date"] < old["date"]:
            best[r["key"]] = r
    pats = []
    for key, r in best.items():
        n, adj, cl = pattern_of_key(key)
        pats.append(Pat(n, adj, cl, r, key))
    return XStore(pats), nrec


def load_states(path):
    out = []
    for line in open(path):
        line = line.strip()
        if line:
            jr = json.loads(line)
            out.append((jr["k4"], state_of_key(jr["k4"]), jr))
    return out


# ------------------------------------------------------------------ chain steps (the mathematics, written from Section 3.3)
def ext_sets(n, closed, v):
    """Contact sets S of a new point: subsets of the points that are not closed which contain the current point;
    the empty set alone if every point is closed."""
    if v < 0:
        return [0]
    others = [u for u in range(n) if not (closed >> u) & 1 and u != v]
    out = []
    for mask in range(1 << len(others)):
        S = 1 << v
        for b, u in enumerate(others):
            if (mask >> b) & 1:
                S |= 1 << u
        out.append(S)
    return out


def extend(n, adj, S):
    return [a | (((S >> i) & 1) << n) for i, a in enumerate(adj)] + [S]


def wlog_forbids_closing(adj, closed, v, root):
    """Rule of the first point of least degree: once the first point is closed, no other point is closed with fewer
    contact neighbours."""
    return v != root and (closed >> root) & 1 and popcount(adj[v]) < popcount(adj[root])
