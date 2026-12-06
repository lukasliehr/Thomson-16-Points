"""Reviewer's test T0: the canonical keys of src/enum16.py against the reviewer's own isomorphism test (rv.py).

    python3 t0_canon.py SRC_DIR [ROUNDS=4000] [SEED=1] [NMAX=13]

(a) canon(G) == canon(relabelled G) for random relabellings, on graphs chosen to stress the search: random graphs,
    graphs with many twins, disjoint unions of equal parts, regular and vertex-transitive graphs, with up to 8 colours.
(b) for pairs of coloured graphs: equal keys  <=>  isomorphic by rv.find_iso (which is checked by rv.check_iso).
(c) the key determines the coloured graph (parse and compare).
(d) sub-pattern test enum16.embeds against rv.embed + rv.check_embedding on random pairs, rooted variants included.
Only reads src/enum16.py (pure Python).
"""
import itertools
import random
import sys

import rv

sys.path.insert(0, sys.argv[1])
import enum16 as e                                          # noqa: E402

rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
NMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 13


def empty(n):
    return [0] * n


def add_edge(adj, i, j):
    adj[i] |= 1 << j
    adj[j] |= 1 << i


def rand_graph(n, p):
    adj = empty(n)
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                add_edge(adj, i, j)
    return adj


def twins_graph(n):
    """A random graph on a few 'types'; every vertex copies the neighbourhood of its type (many twins)."""
    t = rng.randint(1, max(1, n // 2))
    typ = [rng.randrange(t) for _ in range(n)]
    T = [[rng.random() < 0.5 for _ in range(t)] for _ in range(t)]
    inner = [rng.random() < 0.5 for _ in range(t)]
    adj = empty(n)
    for i in range(n):
        for j in range(i + 1, n):
            a, b = typ[i], typ[j]
            if (a == b and inner[a]) or (a != b and (T[min(a, b)][max(a, b)])):
                add_edge(adj, i, j)
    return adj


def union_graph(n):
    """Disjoint copies of a small random graph, plus possibly a rest."""
    k = rng.randint(1, 4)
    c = max(1, n // max(1, rng.randint(2, 4)))
    base = rand_graph(k if k <= c else c, 0.6)
    kk = len(base)
    adj = empty(n)
    off = 0
    while off + kk <= n:
        for i in range(kk):
            for j in rv.bits(base[i]):
                adj[off + i] |= 1 << (off + j)
        off += kk
    return adj


def circulant(n):
    conn = [d for d in range(1, n // 2 + 1) if rng.random() < 0.5]
    adj = empty(n)
    for i in range(n):
        for d in conn:
            add_edge(adj, i, (i + d) % n)
    return adj


def special(n):
    """A few graphs on which colour refinement alone does not split: cycles, two cycles against one, complete
    bipartite, prisms, the Petersen graph (n = 10), the cube (n = 8), the octahedron (n = 6), the icosahedron (n = 12)."""
    choice = rng.randrange(7)
    adj = empty(n)
    if choice == 0 and n >= 3:                              # one cycle
        for i in range(n):
            add_edge(adj, i, (i + 1) % n)
    elif choice == 1 and n >= 6:                            # two cycles
        a = rng.randint(3, n - 3)
        for i in range(a):
            add_edge(adj, i, (i + 1) % a)
        for i in range(n - a):
            add_edge(adj, a + i, a + (i + 1) % (n - a))
    elif choice == 2 and n % 2 == 0 and n >= 6:             # prism or Moebius ladder
        h = n // 2
        for i in range(h):
            add_edge(adj, i, (i + 1) % h)
            add_edge(adj, h + i, h + (i + 1) % h)
            add_edge(adj, i, h + i)
        if rng.random() < 0.5:
            adj = empty(n)
            for i in range(n):
                add_edge(adj, i, (i + 1) % n)
                add_edge(adj, i, (i + h) % n)
    elif choice == 3 and n == 10:                           # Petersen
        for i in range(5):
            add_edge(adj, i, (i + 1) % 5)
            add_edge(adj, 5 + i, 5 + (i + 2) % 5)
            add_edge(adj, i, 5 + i)
    elif choice == 4 and n == 12:                           # icosahedron
        for i in range(5):
            add_edge(adj, 0, 1 + i)
            add_edge(adj, 1 + i, 1 + (i + 1) % 5)
            add_edge(adj, 11, 6 + i)
            add_edge(adj, 6 + i, 6 + (i + 1) % 5)
            add_edge(adj, 1 + i, 6 + i)
            add_edge(adj, 1 + i, 6 + (i + 1) % 5)
    elif choice == 5:                                       # complete multipartite
        parts = [rng.randrange(rng.randint(1, 4)) for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if parts[i] != parts[j]:
                    add_edge(adj, i, j)
    else:
        return circulant(n)
    return adj


def relabel(adj, col, perm):
    n = len(adj)
    out = [0] * n
    for i in range(n):
        for j in rv.bits(adj[i]):
            out[perm[i]] |= 1 << perm[j]
    c2 = [0] * n
    for i in range(n):
        c2[perm[i]] = col[i]
    return out, c2


def colours(n):
    mode = rng.randrange(4)
    if mode == 0:
        return [0] * n
    if mode == 1:
        return [rng.randint(0, 1) for _ in range(n)]
    if mode == 2:                                           # like a state: closed, one current, one first point
        c = [rng.randint(0, 1) for _ in range(n)]
        r = rng.randrange(n)
        c[r] |= 4
        v = rng.randrange(n)
        c[v] = (c[v] & 4) | 2
        return c
    return [rng.randint(0, 7) for _ in range(n)]


def my_iso(n, a1, c1, a2, c2):
    r1, i1 = rv.refine(n, a1, c1)
    r2, i2 = rv.refine(n, a2, c2)
    if i1 != i2:
        return False
    f = rv.find_iso(n, a1, r1, a2, r2)
    if f is None:
        return False
    rv.check_iso(n, a1, c1, a2, c2, f)
    return True


gens = [lambda n: rand_graph(n, rng.choice([0.15, 0.3, 0.5, 0.7])), twins_graph, union_graph, circulant, special]
na = nb = npos = 0
for it in range(rounds):
    n = rng.randint(1, NMAX)
    g = rng.choice(gens)
    adj = g(n)
    col = colours(n)
    key, order = e.canon(n, tuple(adj), col)
    # (c) the key determines the coloured graph
    n2, adj2, col2 = rv.parse_key(key)
    assert n2 == n and my_iso(n, adj, col, adj2, col2), ("key does not describe the graph", n, adj, col, key)
    # (a) invariance
    for _ in range(3):
        perm = list(range(n))
        rng.shuffle(perm)
        a3, c3 = relabel(adj, col, perm)
        k3 = e.canon(n, tuple(a3), c3)[0]
        assert k3 == key, ("canon is not invariant", n, adj, col, perm, key, k3)
        na += 1
    # (b) against a near copy: change one edge or one colour, compare "equal keys" with "isomorphic"
    b = list(adj)
    cb = list(col)
    if n >= 2 and rng.random() < 0.7:
        i, j = rng.sample(range(n), 2)
        b[i] ^= 1 << j
        b[j] ^= 1 << i
        if rng.random() < 0.5 and n >= 3:                   # and change it back somewhere else: often isomorphic again
            i2, j2 = rng.sample(range(n), 2)
            b[i2] ^= 1 << j2
            b[j2] ^= 1 << i2
    else:
        i = rng.randrange(n)
        j = rng.randrange(n)
        cb[i], cb[j] = cb[j], cb[i]
    perm = list(range(n))
    rng.shuffle(perm)
    b, cb = relabel(b, cb, perm)
    kb = e.canon(n, tuple(b), cb)[0]
    isom = my_iso(n, adj, col, b, cb)
    assert (kb == key) == isom, ("keys and isomorphism disagree", n, adj, col, b, cb, key, kb, isom)
    nb += 1
    npos += isom
print(f"(a) {na} relabellings: keys invariant; (b) {nb} pairs: equal keys <=> isomorphic ({npos} isomorphic pairs); (c) keys parse to the graph")

# (d) sub-patterns
nd = nh = nr = 0
for it in range(rounds):
    n = rng.randint(2, 9)
    m = rng.randint(1, n)
    adjP = rng.choice(gens[:3])(n)
    clP = rng.getrandbits(n) & rng.getrandbits(n) if rng.random() < 0.8 else (1 << n) - 1
    if rng.random() < 0.6:
        U = rng.sample(range(n), m)
        _, adjM, clM = e.sub(n, tuple(adjP), clP, U)
        adjM = list(adjM)
        if rng.random() < 0.5:
            clM &= rng.getrandbits(m)
    else:
        adjM = rng.choice(gens[:3])(m)
        clM = rng.getrandbits(m) & rng.getrandbits(m)
    M = rv.Pat(m, adjM, clM)
    ref = e.embeds(m, adjM, clM, n, adjP, clP)
    img = rv.embed(M, n, adjP, clP)
    if img is not None:
        rv.check_embedding(M, n, adjP, clP, img)
    assert ref == (img is not None), ("embeds disagree", m, adjM, clM, n, adjP, clP)
    nd += 1
    nh += ref
    # brute force for small cases
    if n <= 6:
        brute = False
        for im in itertools.permutations(range(n), m):
            try:
                rv.check_embedding(M, n, adjP, clP, list(im))
                brute = True
                break
            except AssertionError:
                pass
        assert brute == ref, ("brute force disagrees", m, adjM, clM, n, adjP, clP)
    # rooted variant: r -> f
    f = rng.randrange(n)
    r = rng.randrange(m)
    ref2 = e.embeds(m, adjM, clM, n, adjP, clP, (r, f))
    mine = False
    if n <= 7:
        for im in itertools.permutations(range(n), m):
            if im[r] != f:
                continue
            try:
                rv.check_embedding(M, n, adjP, clP, list(im))
                mine = True
                break
            except AssertionError:
                pass
        assert mine == ref2, ("rooted embeds disagree with brute force", m, adjM, clM, n, adjP, clP, r, f)
        nr += 1
print(f"(d) {nd} pairs: enum16.embeds == rv.embed ({nh} embed); brute force agrees on the small ones; {nr} rooted cases agree with brute force")
print("T0 passed")
