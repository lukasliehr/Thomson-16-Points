"""Reviewer's own helpers (independent of top30/covercheck.py; standard library only).

A box is a pair (lo, hi) of lists of 120 integers: the ends of the closed intervals multiplied by SCALE.
SCALE = 20000 = 2 * 10000, so that midpoints of consecutive grid values k/10000 are integers.
Pairs are indexed in the order (0,1), (0,2), ..., (14,15).
"""
import json
import os
from fractions import Fraction

N = 16
PAIRS = [(a, b) for a in range(N) for b in range(a + 1, N)]
IDX = {}
for _i, (_a, _b) in enumerate(PAIRS):
    IDX[(_a, _b)] = _i
    IDX[(_b, _a)] = _i
NP = len(PAIRS)
SCALE = 20000

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))          # .../N16
TOP30 = os.path.join(ROOT, "top30")
NEAR = os.path.join(ROOT, "cfg", "near-r-30-d120-b120-D6-c0030.json")


def parse_rat(s):
    """'p/q' or 'p' (strings) or an integer -> Fraction.  Anything else is refused (as exact/check16.py does)."""
    if isinstance(s, bool):
        raise ValueError("bool")
    if isinstance(s, int):
        return Fraction(s)
    if not isinstance(s, str):
        raise ValueError(f"not a rational: {s!r}")
    parts = s.split("/")
    if len(parts) == 1:
        return Fraction(int(parts[0]))
    if len(parts) == 2:
        q = int(parts[1])
        if q <= 0:
            raise ValueError("denominator")
        return Fraction(int(parts[0]), q)
    raise ValueError(f"not a rational: {s!r}")


def load_frac(path):
    """The box of a configuration file as two lists of 120 Fractions."""
    c = json.load(open(path))
    if c.get("class_sizes") != [1] * N:
        raise ValueError(f"{path}: class sizes")
    lo, hi = [None] * NP, [None] * NP
    for k, v in c["pair_bounds"].items():
        a, b = (int(x) for x in k.split(","))
        if a == b or not (0 <= a < N and 0 <= b < N):
            raise ValueError(f"{path}: pair {k}")
        i = IDX[(a, b)]
        if lo[i] is not None:
            raise ValueError(f"{path}: pair {k} twice")
        if len(v) != 2:
            raise ValueError(f"{path}: interval {k}")
        lo[i], hi[i] = parse_rat(v[0]), parse_rat(v[1])
        if lo[i] > hi[i]:
            raise ValueError(f"{path}: empty interval {k}")
    if any(x is None for x in lo):
        raise ValueError(f"{path}: pair missing")
    return lo, hi


def load(path):
    """The box of a configuration file in integers (ends times SCALE); refuses ends that are not multiples of 1/SCALE."""
    lo, hi = load_frac(path)
    out = []
    for arr in (lo, hi):
        row = []
        for x in arr:
            y = x * SCALE
            if y.denominator != 1:
                raise ValueError(f"{path}: end {x} is not a multiple of 1/{SCALE}")
            row.append(int(y))
        out.append(row)
    return out[0], out[1]


def graph_of(W, theta=Fraction(3, 10), top=Fraction(19, 25)):
    """Adjacency matrix of a whole contact cell; raises if some pair is neither [theta, top] nor [-1, theta]."""
    th, tp, m1 = int(theta * SCALE), int(top * SCALE), -SCALE
    adj = [[0] * N for _ in range(N)]
    for i, (a, b) in enumerate(PAIRS):
        iv = (W[0][i], W[1][i])
        if iv == (th, tp):
            adj[a][b] = adj[b][a] = 1
        elif iv != (m1, th):
            raise ValueError(f"not a whole contact cell at {a},{b}: {iv}")
    return adj


def automorphisms(adj):
    """All permutations g with adj[g a][g b] == adj[a][b] (own search: images chosen vertex by vertex, checked against
    all earlier vertices; afterwards every result is re-verified on all pairs, and the set is checked to be a group)."""
    res = []
    img = [None] * N
    taken = [False] * N

    def go(v):
        if v == N:
            res.append(tuple(img))
            return
        for w in range(N):
            if taken[w]:
                continue
            ok = True
            for u in range(v):
                if adj[v][u] != adj[w][img[u]]:
                    ok = False
                    break
            if ok:
                img[v] = w
                taken[w] = True
                go(v + 1)
                taken[w] = False
                img[v] = None
    go(0)
    for g in res:
        assert sorted(g) == list(range(N))
        assert all(adj[g[a]][g[b]] == adj[a][b] for a in range(N) for b in range(N))
    s = set(res)
    for g in res:                                           # closed under composition: a group
        for h in res:
            assert tuple(g[h[a]] for a in range(N)) in s
    return res


def perm_on_pairs(g):
    """sigma with sigma[index of (a,b)] = index of (g a, g b)."""
    return [IDX[(g[a], g[b])] for (a, b) in PAIRS]


def image(box, g):
    """g.C with (g.C)[g a, g b] = C[a, b]."""
    lo, hi = box
    s = perm_on_pairs(g)
    lo2, hi2 = [None] * NP, [None] * NP
    for i in range(NP):
        lo2[s[i]] = lo[i]
        hi2[s[i]] = hi[i]
    return lo2, hi2


def relabel_point(x, g):
    """The Gram entries of the relabelled configuration: x'[a, b] = x[g a, g b]."""
    s = perm_on_pairs(g)
    return [x[s[i]] for i in range(NP)]


def point_in(x, box):
    lo, hi = box
    for i in range(NP):
        v = x[i]
        if v < lo[i] or v > hi[i]:
            return False
    return True


def box_in(A, D):
    for i in range(NP):
        if A[0][i] < D[0][i] or A[1][i] > D[1][i]:
            return False
    return True


def candidate_lists():
    """The file lists of 10.10: near cell, nested boxes, the 66 slabs, the 29 torn cells."""
    cfg = os.path.join(TOP30, "cfg")
    hulls = [os.path.join(cfg, f"onion-th3_10-hull{b}.json") for b in ("0.12", "0.15", "0.20", "0.25", "0.30", "W")]
    slabs = []
    for line in open(os.path.join(TOP30, "try", "slabnames.txt")):
        w = line.split()
        if w and w[0].startswith("onion"):
            slabs.append(os.path.join(cfg, w[0] + ".json"))
    torn = sorted(os.path.join(cfg, f) for f in os.listdir(cfg)
                  if f.startswith("onion-th3_10-torn0-p") and f.endswith(".json"))
    return NEAR, hulls, slabs, torn


def graph_lists():
    """{gNNN: (whole file, [cell files])} from top30/try/acells.txt."""
    cfg = os.path.join(TOP30, "cfg")
    out = {}
    for line in open(os.path.join(TOP30, "try", "acells.txt")):
        w = line.split()
        if not w:
            continue
        gname = w[0].split("-")[0]
        out.setdefault(gname, (os.path.join(cfg, gname + "-whole.json"), []))[1].append(os.path.join(cfg, w[0] + ".json"))
    return out


def fmt(v):
    return str(Fraction(v, SCALE))
