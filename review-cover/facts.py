"""Basic facts about the files of 10.10, recomputed with the reviewer's own loader."""
import os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *

near, hulls, slabs, torn = candidate_lists()
print("slabs", len(slabs), "torn", len(torn), "hulls", len(hulls))
for f in [near] + hulls + slabs + torn:
    assert os.path.exists(f), f
# denominators
dens = set()
for f in [near] + hulls + slabs + torn:
    lo, hi = load_frac(f)
    for x in lo + hi:
        dens.add(x.denominator)
    # degenerate intervals / hi >= 1 ?
    for i in range(NP):
        if lo[i] >= hi[i]:
            print("DEGENERATE interval", f, PAIRS[i], lo[i], hi[i])
        if hi[i] >= 1 or lo[i] < -1:
            print("OUT OF RANGE", f, PAIRS[i], lo[i], hi[i])
print("denominators that occur:", sorted(dens))

W = load(hulls[-1])
adj = graph_of(W)
aut = automorphisms(adj)
print("edges", sum(map(sum, adj)) // 2, "degrees", sorted(sum(r) for r in adj), "automorphisms", len(aut))
NPb = load(near)
Q0 = load(hulls[0])
fixing = [g for g in aut if image(NPb, g) == NPb]
other = [g for g in aut if image(NPb, g) != NPb]
print("automorphisms mapping the near cell to itself:", len(fixing), "others:", len(other))
imgs = {(tuple(image(NPb, g)[0]), tuple(image(NPb, g)[1])) for g in aut}
print("distinct images of the near cell:", len(imgs))
NM = image(NPb, other[0])
assert all(image(NPb, g) == NM for g in other)
# hull boxes invariant and nested
Q = [load(f) for f in hulls]
for j, q in enumerate(Q):
    assert all(image(q, g) == q for g in aut), ("not invariant", hulls[j])
    if j:
        assert box_in(Q[j - 1], q), ("not nested", hulls[j])
print("hull boxes invariant under all automorphisms and nested: True")
print("near cell inside hull0.12:", box_in(NPb, Q0), " N- inside hull0.12:", box_in(NM, Q0))
# swapped pairs = pairs where the near cell differs from hull0.12
sw = [i for i in range(NP) if (NPb[0][i], NPb[1][i]) != (Q0[0][i], Q0[1][i])]
swm = [i for i in range(NP) if (NM[0][i], NM[1][i]) != (Q0[0][i], Q0[1][i])]
print("pairs where N+ differs from hull0.12:", len(sw), "; where N- differs:", len(swm), "; same set:", set(sw) == set(swm))
for i in sw:
    print("  ", PAIRS[i], "hull [%s, %s]  N+ [%s, %s]  N- [%s, %s]" % tuple(fmt(v) for v in (Q0[0][i], Q0[1][i], NPb[0][i], NPb[1][i], NM[0][i], NM[1][i])))
# orbits of pairs under Aut
seen, orbs = set(), []
for i in range(NP):
    if i in seen:
        continue
    o = {perm_on_pairs(g)[i] for g in aut}
    seen |= o
    orbs.append(sorted(o))
print("orbits of pairs under the automorphisms:", len(orbs), "sizes", [len(o) for o in orbs], "representatives", [PAIRS[o[0]] for o in orbs])
print("swapped pairs form orbits:", [len(o) for o in orbs if set(o) & set(sw)], "all inside:", all(set(o) <= set(sw) for o in orbs if set(o) & set(sw)))
