"""Piece 2: the orbits of the ordered pairs (p, q) of distinct swapped pairs, recomputed from the files alone, and the
29 torn files against them."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *

near, hulls, slabs, torn = candidate_lists()
W = load(hulls[-1]); Q0 = load(hulls[0]); NPb = load(near)
aut = automorphisms(graph_of(W))
fix = [image(NPb, g) == NPb for g in aut]
assert sum(fix) == 12
NM = image(NPb, [g for g, f in zip(aut, fix) if not f][0])
sw = [i for i in range(NP) if (NPb[0][i], NPb[1][i]) != (Q0[0][i], Q0[1][i])]
assert len(sw) == 24
# class P+ : N+ cuts from below (the pair is higher in G* than at the saddle); P- : from above
Pp = [i for i in sw if NPb[0][i] > Q0[0][i]]
Pm = [i for i in sw if NPb[1][i] < Q0[1][i]]
assert len(Pp) == 12 and len(Pm) == 12 and not set(Pp) & set(Pm)
sig = [perm_on_pairs(g) for g in aut]

# is the action on swapped pairs simply transitive?
for i in sw[:1]:
    stab = [k for k, s in enumerate(sig) if s[i] == i]
    print("stabiliser of the swapped pair", PAIRS[i], "in the 24 automorphisms: order", len(stab))
# the action: fixing g: (p,q)->(gp,gq); exchanging g: (p,q)->(gq,gp)
def act(k, p, q):
    s = sig[k]
    return (s[p], s[q]) if fix[k] else (s[q], s[p])
# check that this IS an action of the group on ordered pairs (composition law), otherwise "orbits" would be meaningless
comp = {}
for a, g in enumerate(aut):
    for b, h in enumerate(aut):
        comp[(a, b)] = aut.index(tuple(g[h[x]] for x in range(N)))          # (g o h)(x) = g(h(x))
bad = 0
for a in range(len(aut)):
    for b in range(len(aut)):
        c = comp[(a, b)]
        assert fix[c] == (fix[a] == fix[b])                                    # the exchanging ones form the nontrivial coset
        for (p, q) in [(sw[0], sw[1]), (sw[2], sw[7]), (sw[5], sw[20])]:
            if act(a, *act(b, p, q)) != act(c, p, q):
                bad += 1
print("composition law violated:", bad, "times (0 = it is a group action)")
seen, orbs = {}, []
for p in sw:
    for q in sw:
        if p == q or (p, q) in seen:
            continue
        o = {act(k, p, q) for k in range(len(aut))}
        # closure check
        o2 = set(o)
        for (x, y) in list(o):
            for k in range(len(aut)):
                o2.add(act(k, x, y))
        assert o2 == o
        for z in o:
            seen[z] = len(orbs)
        orbs.append(o)
print("ordered pairs:", len(seen), "orbits:", len(orbs))
from collections import Counter
print("orbit sizes:", sorted(Counter(len(o) for o in orbs).items()))
def typ(p, q):
    return ("+" if p in Pp else "-") + ("+" if q in Pp else "-")
tc = Counter()
for o in orbs:
    ts = {typ(p, q) for (p, q) in o}
    tc[tuple(sorted(ts))] += 1
print("types of the orbits (classes of p, q over the orbit):", dict(tc))
# an orbit under the naive action (p,q)->(gp,gq) for all 24: how many orbits would that give?
seen2, n2 = set(), 0
for p in sw:
    for q in sw:
        if p == q or (p, q) in seen2:
            continue
        seen2 |= {(sig[k][p], sig[k][q]) for k in range(len(aut))}
        n2 += 1
print("orbits under the (wrong) action (p,q)->(gp,gq) for all 24:", n2)

# the 29 files: T(p, q) = hull0.12 with p beyond-or-at the cut of N- (far towards G*) and q beyond-or-at the cut of N+
def torn_box(p, q):
    lo, hi = list(Q0[0]), list(Q0[1])
    # p far towards G*: outside N-.  N- cuts p from one side.
    if NM[0][p] > Q0[0][p]:
        hi[p] = NM[0][p]
    else:
        lo[p] = NM[1][p]
    if NPb[0][q] > Q0[0][q]:
        hi[q] = NPb[0][q]
    else:
        lo[q] = NPb[1][q]
    return lo, hi
hit = Counter()
for f in torn:
    B = load(f)
    diff = [i for i in range(NP) if (B[0][i], B[1][i]) != (Q0[0][i], Q0[1][i])]
    assert len(diff) == 2 and set(diff) <= set(sw), (f, diff)
    name = os.path.basename(f)
    cand = [(p, q) for (p, q) in [(diff[0], diff[1]), (diff[1], diff[0])] if torn_box(p, q) == B]
    # the file must be exactly T(p,q) or contain it
    if len(cand) != 1:
        cont = [(p, q) for (p, q) in [(diff[0], diff[1]), (diff[1], diff[0])] if box_in(torn_box(p, q), B)]
        print("NOT EXACTLY a T(p,q):", name, "candidates containing:", [(PAIRS[p], PAIRS[q]) for p, q in cont])
        for i in diff:
            print("     ", PAIRS[i], fmt(B[0][i]), fmt(B[1][i]), " hull", fmt(Q0[0][i]), fmt(Q0[1][i]), " N+", fmt(NPb[0][i]), fmt(NPb[1][i]), " N-", fmt(NM[0][i]), fmt(NM[1][i]))
        cand = cont
    assert len(cand) == 1, name
    p, q = cand[0]
    # compare with the file name
    w = name.replace("onion-th3_10-torn0-p", "").replace("-r0.03.json", "").split("-q")
    pn = tuple(int(x) for x in w[0].split("_")); qn = tuple(int(x) for x in w[1].split("_"))
    assert PAIRS[p] == pn and PAIRS[q] == qn, (name, PAIRS[p], PAIRS[q])
    hit[seen[(p, q)]] += 1
print("torn files:", len(torn), "; orbits hit:", len(hit), "; orbits hit more than once:", sum(1 for v in hit.values() if v > 1),
      "; orbits not hit:", len(orbs) - len(hit))
# compare with try/tornall.txt (orbit size, type)
exp = {}
for line in open(os.path.join(TOP30, "try", "tornall.txt")):
    w = line.split()
    exp[w[0]] = (int(w[2]), w[4])
okk = True
for f in torn:
    name = os.path.basename(f)[:-5]
    B = load(f)
    diff = [i for i in range(NP) if (B[0][i], B[1][i]) != (Q0[0][i], Q0[1][i])]
    w = name.replace("onion-th3_10-torn0-p", "").replace("-r0.03", "").split("-q")
    p = IDX[tuple(int(x) for x in w[0].split("_"))]; q = IDX[tuple(int(x) for x in w[1].split("_"))]
    mine = (len(orbs[seen[(p, q)]]), typ(p, q))
    if mine != exp[name]:
        okk = False
        print("tornall.txt differs:", name, mine, exp[name])
print("orbit sizes and types of tornall.txt agree with the recomputation:", okk)
# the old list T(P+[0], q): which orbits does it hit
p0 = Pp[0]
old = Counter(seen[(p0, q)] for q in sw if q != p0)
print("old list T(P+[0], q): first pair", PAIRS[p0], "; orbits hit:", len(old), "; hit twice:", sum(1 for v in old.values() if v == 2),
      "; ordered pairs in the orbits not hit:", sum(len(o) for k, o in enumerate(orbs) if k not in old))
# reflections: orbits of size 12 <-> an exchanging involution g with g p = q
n12 = 0
for o in orbs:
    if len(o) == 12:
        (p, q) = next(iter(o))
        st = [k for k in range(len(aut)) if act(k, p, q) == (p, q) and aut[k] != tuple(range(N))]
        assert len(st) == 1 and not fix[st[0]]
        g = aut[st[0]]
        assert tuple(g[g[x]] for x in range(N)) == tuple(range(N))
        n12 += 1
print("orbits of 12 with a stabilising exchanging involution:", n12)
