"""Enumeration of contact patterns along breadth-first chains (Section 3.3 of STRATEGY.md): combinatorial core.
Pure Python (graphs on at most 16 vertices as lists of bit masks); no solver here.  Floating point study; nothing is a proof.

Pattern  (n, adj, closed):  n labelled points with the contact graph adj (adj[i] = bit mask of the neighbours of i) and
    the set `closed` (bit mask) of labelled points that no unlabelled point is in contact with.  Its cell: labelled pairs
    in [theta, top] (edge) or [-1, theta] (no edge); the 16 - n unlabelled points one class, with [-1, theta] to the closed
    points and [-1, top] to everything else.
Sub-pattern on a set U of labelled points: the induced graph, and closed are the closed points of U all of whose
    neighbours lie in U (a closed point with a neighbour outside U has an "unlabelled" neighbour in the smaller pattern).
    cell(pattern) is contained in cell(sub-pattern), so:  sub-pattern excluded => pattern excluded,
    pattern not excluded => sub-pattern not excluded.
State    (n, adj, closed, v, root):  a pattern, the current point v (not closed; -1 if all points are closed) and the
    first point of the chain.  Steps:  (extension) a new point n in contact with a set S of points that are not closed,
    v in S;  (closing) v becomes closed and the next current point is chosen by `next_current`.

The rule for the next current point.  STRATEGY.md says "the first labelled point that is not closed", which depends on the
order of labelling; the states are counted there up to isomorphism of (graph, closed set, current point), which forgets
that order.  Here the rule depends on the state only (so that states can be identified up to isomorphism): among the
points that are not closed, take the lowest layer (graph distance from the first point of the chain: breadth first), then
the largest number of closed neighbours, then the largest number of labelled neighbours, then the first in a canonical
labelling.  Any rule gives a valid chain.
"""

N = 16


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def popcount(x):
    return x.bit_count()


# --------------------------------------------------------------------------------------------- canonical forms
def _refine(n, nb, c):
    k = len(set(c))
    while True:
        sig = [(c[v], tuple(sorted([c[u] for u in nb[v]]))) for v in range(n)]
        rank = {s: i for i, s in enumerate(sorted(set(sig)))}
        c = [rank[s] for s in sig]
        if len(rank) == k:
            return c
        k = len(rank)


def canon(n, adj, col):
    """Canonical form of a vertex-coloured graph (colours: small non-negative integers).
    Returns (key, order): key = string, equal for isomorphic coloured graphs and only for those; order[i] = the vertex at
    canonical position i.  Individualisation and refinement over all branches; twins are branched on once."""
    if n == 0:
        return "0..0", []
    nb = [list(bits(adj[v])) for v in range(n)]
    best_key, best_order = None, None
    stack = [list(col)]
    while stack:
        c = _refine(n, nb, stack.pop())
        if max(c) == n - 1:
            order = [0] * n
            for v in range(n):
                order[c[v]] = v
            a = 0
            for i in range(n):
                row = 0
                for u in nb[order[i]]:
                    row |= 1 << c[u]
                a = (a << n) | row
            key = (tuple(col[v] for v in order), a)
            if best_key is None or key < best_key:
                best_key, best_order = key, order
            continue
        cells = {}
        for v in range(n):
            cells.setdefault(c[v], []).append(v)
        tgt = min((len(vs), cc) for cc, vs in cells.items() if len(vs) > 1)[1]
        reps = []
        for v in cells[tgt]:
            bv = 1 << v
            for u in reps:
                m = bv | (1 << u)
                if (adj[u] | m) == (adj[v] | m):
                    break
            else:
                reps.append(v)
        for v in reps:
            c2 = [2 * x + 1 for x in c]
            c2[v] -= 1
            stack.append(c2)
    return f"{n}.{''.join(map(str, best_key[0]))}.{best_key[1]:x}", best_order


def from_key(key):
    """(n, adj, colours) of a canonical key."""
    a, b, c = key.split(".")
    n = int(a)
    cols = [int(ch) for ch in b]
    x = int(c, 16)
    mask = (1 << n) - 1
    adj = [(x >> (n * (n - 1 - i))) & mask for i in range(n)]
    return n, adj, cols


def relabel(n, adj, order):
    """Adjacency in the labelling in which position i is the old vertex order[i]."""
    pos = [0] * n
    for i, v in enumerate(order):
        pos[v] = i
    out = []
    for i in range(n):
        row = 0
        for u in bits(adj[order[i]]):
            row |= 1 << pos[u]
        out.append(row)
    return out


def mapmask(mask, order):
    out = 0
    for i, v in enumerate(order):
        if (mask >> v) & 1:
            out |= 1 << i
    return out


def pkey(n, adj, closed):
    """Canonical key of a pattern (colour 1 = closed)."""
    return canon(n, adj, [(closed >> v) & 1 for v in range(n)])[0]


def pat_of_key(key):
    n, adj, cols = from_key(key)
    closed = 0
    for i, c in enumerate(cols):
        if c & 1:
            closed |= 1 << i
    return n, adj, closed


def gkey(n, adj):
    return canon(n, adj, [0] * n)[0]


def skey(st):
    """Keys of a state: (graph, closed, current, first point), (graph, closed, current), (graph, closed), graph."""
    n, adj, closed, v, root = st
    c4 = [((closed >> u) & 1) | (2 if u == v else 0) | (4 if u == root else 0) for u in range(n)]
    c3 = [x & 3 for x in c4]
    c2 = [x & 1 for x in c4]
    return canon(n, adj, c4)[0], canon(n, adj, c3)[0], canon(n, adj, c2)[0], canon(n, adj, [0] * n)[0]


# --------------------------------------------------------------------------------------------- patterns
def sub(n, adj, closed, U):
    """The sub-pattern on the list U of vertices (new labels in the order of U)."""
    pos = {}
    um = 0
    for i, v in enumerate(U):
        pos[v] = i
        um |= 1 << v
    nadj, ncl = [], 0
    for i, v in enumerate(U):
        row = 0
        for u in bits(adj[v] & um):
            row |= 1 << pos[u]
        nadj.append(row)
        if (closed >> v) & 1 and (adj[v] & ~um) == 0:
            ncl |= 1 << i
    return len(U), nadj, ncl


def dists(n, adj, src):
    d = [99] * n
    if src < 0:
        return d
    d[src] = 0
    front = [src]
    while front:
        new = []
        for v in front:
            for u in bits(adj[v]):
                if d[u] == 99:
                    d[u] = d[v] + 1
                    new.append(u)
        front = new
    return d


def near_order(n, adj, closed, f):
    """The labelled points in the order of nearness to the focus f: graph distance, then many neighbours among the
    points already taken, then closed points first, then the label."""
    d = dists(n, adj, f)
    order, inm = [f], 1 << f
    rest = [u for u in range(n) if u != f]
    while rest:
        best = min(rest, key=lambda u: (d[u], -popcount(adj[u] & inm), -((closed >> u) & 1), u))
        order.append(best)
        inm |= 1 << best
        rest.remove(best)
    return order


def match_order(n, adj, r):
    """Order in which the matcher assigns the vertices of a pattern, starting with r: most assigned neighbours first."""
    order, placed = [r], 1 << r
    while len(order) < n:
        best = max((u for u in range(n) if not (placed >> u) & 1), key=lambda u: (popcount(adj[u] & placed), popcount(adj[u]), -u))
        order.append(best)
        placed |= 1 << best
    return order


def embeds(m, adjM, clM, n, adjP, clP, root=None):
    """Is the pattern M a sub-pattern of P?  (an injective map of the vertices of M into those of P that preserves edges
    and non-edges, maps closed points of M to closed points of P, and such that all neighbours in P of the image of a
    closed point of M are images.)  root = (r, f): only maps with r -> f.  Reference implementation (slow)."""
    if m > n:
        return False
    degM = [popcount(a) for a in adjM]
    degP = [popcount(a) for a in adjP]

    def ok(i, u):
        if (clM >> i) & 1:
            return (clP >> u) & 1 == 1 and degP[u] == degM[i]
        return degP[u] >= degM[i] and (n - 1 - degP[u]) >= (m - 1 - degM[i])
    order = match_order(m, adjM, root[0] if root else 0)
    img = [0] * m

    def rec(t, used):
        if t == m:
            return True
        i = order[t]
        req = 0
        for s in range(t):
            j = order[s]
            if (adjM[i] >> j) & 1:
                req |= 1 << img[j]
        for u in range(n):
            if not (used >> u) & 1 and (adjP[u] & used) == req and ok(i, u):
                img[i] = u
                if rec(t + 1, used | (1 << u)):
                    return True
        return False
    if root:
        r, f = root
        if not ok(r, f):
            return False
        img[r] = f
        return rec(1, 1 << f)
    return rec(0, 0)


# --------------------------------------------------------------------------------------------- states
START = (1, (0,), 0, 0, 0)


def next_current(n, adj, closed, root):
    """The rule for the current point (see the head of the file); -1 if every point is closed."""
    opn = ((1 << n) - 1) & ~closed
    if not opn:
        return -1
    d = dists(n, adj, root)
    cand = list(bits(opn))
    m = min(d[u] for u in cand)
    cand = [u for u in cand if d[u] == m]
    if len(cand) > 1:
        m = max(popcount(adj[u] & closed) for u in cand)
        cand = [u for u in cand if popcount(adj[u] & closed) == m]
    if len(cand) > 1:
        m = max(popcount(adj[u]) for u in cand)
        cand = [u for u in cand if popcount(adj[u]) == m]
    if len(cand) > 1:
        col = [((closed >> u) & 1) | (4 if u == root else 0) for u in range(n)]
        order = canon(n, adj, col)[1]
        pos = {v: i for i, v in enumerate(order)}
        cand.sort(key=lambda u: pos[u])
    return cand[0]


def close_state(st):
    """The state after the current point has been closed."""
    n, adj, closed, v, root = st
    c2 = closed | (1 << v)
    return (n, adj, c2, next_current(n, adj, c2, root), root)


def extend_state(st, S):
    """The state with a new point n in contact with the set S (bit mask) of labelled points."""
    n, adj, closed, v, root = st
    nadj = tuple(a | (((S >> i) & 1) << n) for i, a in enumerate(adj)) + (S,)
    return (n + 1, nadj, closed, (v if v >= 0 else n), root)


def ext_sets(st):
    """All admissible sets S for the extensions of a state: subsets of the points that are not closed, containing the
    current point (the empty set only if every point is closed)."""
    n, adj, closed, v, root = st
    if v < 0:
        return [0]
    others = ((1 << n) - 1) & ~closed & ~(1 << v)
    out = []
    T = others
    while True:
        out.append(T | (1 << v))
        if T == 0:
            break
        T = (T - 1) & others
    return out


def remove_vertex(st, w):
    """The state without the labelled point w (the labels above w move down by one)."""
    n, adj, closed, v, root = st
    low = (1 << w) - 1

    def sq(m):
        return (m & low) | ((m >> (w + 1)) << w)

    def ix(x):
        return x if x < w else x - 1
    nadj = tuple(sq(adj[i]) for i in range(n) if i != w)
    return (n - 1, nadj, sq(closed), (ix(v) if v >= 0 else -1), ix(root))


def predecessors(st):
    """The states P with a step P -> st, as (kind, key, state): kind 'c' (the current point of P was closed) or 'e' (st is
    P with one more point).  Formal predecessors: whether P itself can be reached is not tested here."""
    n, adj, closed, v, root = st
    k4 = canon_state(st)[0]
    out = {}
    for u in bits(closed):
        P = (n, adj, closed & ~(1 << u), u, root)
        if canon_state(close_state(P))[0] == k4:
            kp, cp = canon_state(P)
            out[kp] = ("c", kp, cp)
    if v >= 0:
        for w in bits(adj[v]):
            if w == root or (closed >> w) & 1 or adj[w] & closed:
                continue
            kp, cp = canon_state(remove_vertex(st, w))
            out[kp] = ("e", kp, cp)
        if adj[v] == 0 and n > 1 and v != root and closed == ((1 << n) - 1) & ~(1 << v):
            kp, cp = canon_state(remove_vertex((n, adj, closed, -1, root), v))
            out[kp] = ("e", kp, cp)
    return list(out.values())


def canon_state(st, with_order=False):
    """The state in the canonical labelling of its key (graph, closed, current, first point); with_order: also the list
    `order` (order[i] = the old label of the point with the new label i)."""
    n, adj, closed, v, root = st
    c4 = [((closed >> u) & 1) | (2 if u == v else 0) | (4 if u == root else 0) for u in range(n)]
    key, order = canon(n, adj, c4)
    pos = {u: i for i, u in enumerate(order)}
    cst = (n, tuple(relabel(n, adj, order)), mapmask(closed, order), (pos[v] if v >= 0 else -1), pos[root])
    return (key, cst, order) if with_order else (key, cst)


# --------------------------------------------------------------------------------------------- tests
def _selftest(seed=0, rounds=300):
    import random
    import itertools
    rng = random.Random(seed)

    def rand_graph(n, p):
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        return adj
    # canonical form: invariant under relabelling; different for non-isomorphic graphs (brute force for n <= 6)
    for _ in range(rounds):
        n = rng.randint(1, 9)
        adj = rand_graph(n, rng.choice([0.2, 0.4, 0.6]))
        col = [rng.randint(0, 1) for _ in range(n)]
        k1, o1 = canon(n, adj, col)
        perm = list(range(n))
        rng.shuffle(perm)
        adj2 = relabel(n, adj, perm)
        col2 = [col[perm[i]] for i in range(n)]
        k2, o2 = canon(n, adj2, col2)
        assert k1 == k2, (n, adj, col, perm)
        nn, a3, c3 = from_key(k1)
        assert canon(nn, a3, c3)[0] == k1
        assert relabel(n, adj, o1) == a3 and [col[v] for v in o1] == c3
    cnt = {}
    for n in range(1, 7):
        keys = set()
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(pairs)):
            adj = [0] * n
            for b, (i, j) in enumerate(pairs):
                if (mask >> b) & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            keys.add(gkey(n, adj))
        cnt[n] = len(keys)
    assert cnt == {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156}, cnt
    # sub-pattern test against brute force
    nt = 0
    for _ in range(rounds):
        n = rng.randint(2, 7)
        m = rng.randint(1, n)
        adjP = rand_graph(n, 0.45)
        clP = rng.getrandbits(n) & rng.getrandbits(n)
        if rng.random() < 0.6:
            U = rng.sample(range(n), m)
            _, adjM, clM = sub(n, adjP, clP, U)
            if rng.random() < 0.5:
                clM &= rng.getrandbits(m)
        else:
            adjM = rand_graph(m, 0.45)
            clM = rng.getrandbits(m) & rng.getrandbits(m)
        brute = False
        for img in itertools.permutations(range(n), m):
            good = True
            for i in range(m):
                for j in range(i + 1, m):
                    if ((adjM[i] >> j) & 1) != ((adjP[img[i]] >> img[j]) & 1):
                        good = False
                        break
                if not good:
                    break
                if (clM >> i) & 1:
                    im = sum(1 << x for x in img)
                    if not (clP >> img[i]) & 1 or adjP[img[i]] & ~im:
                        good = False
                        break
            if good:
                brute = True
                break
        assert embeds(m, adjM, clM, n, adjP, clP) == brute, (m, adjM, clM, n, adjP, clP)
        nt += brute
    print(f"selftest: canonical forms and sub-pattern test agree with brute force ({nt} of {rounds} random pairs embed); "
          f"graphs on 1..6 vertices: {cnt}")


if __name__ == "__main__":
    _selftest()
