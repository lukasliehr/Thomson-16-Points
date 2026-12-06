import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import sample_cover as sc
os.environ["DROP"] = "torn0-p0_7"
W, cells, names, Q = sc.setup_candidate()
aut = automorphisms(graph_of(W)); sigmas = [perm_on_pairs(g) for g in aut]
NPb = cells[0]; NM = image(NPb, [g for g in aut if image(NPb, g) != NPb][0]); Q0 = Q[0]
sw = [i for i in range(NP) if (NPb[0][i], NPb[1][i]) != (Q0[0][i], Q0[1][i])]
mid = ([max(Q0[0][i], NPb[0][i], NM[0][i]) for i in range(NP)], [min(Q0[1][i], NPb[1][i], NM[1][i]) for i in range(NP)])
rng = random.Random(5)
from collections import Counter
cnt = Counter()
for n in range(2000):
    x = [rng.randint(Q0[0][i], Q0[1][i]) for i in range(NP)]
    for i in sw:
        x[i] = rng.randint(mid[0][i], mid[1][i])
    p, q = rng.sample(sw, 2)
    for i, C in ((p, NM), (q, NPb)):
        if C[0][i] > Q0[0][i]:
            x[i] = rng.randint(Q0[0][i], C[0][i] - 1)
        else:
            x[i] = rng.randint(C[1][i] + 1, Q0[1][i])
    inP, inM = point_in(x, NPb), point_in(x, NM)
    hit = sc.covered(x, cells, sigmas)
    cnt[(inP, inM, os.path.basename(names[hit[0]])[:40] if hit else None)] += 1
    if n < 2:
        print("p", PAIRS[p], fmt(x[p]), "q", PAIRS[q], fmt(x[q]), "in N+", inP, "in N-", inM, "hit", hit and os.path.basename(names[hit[0]]))
for k, v in sorted(cnt.items(), key=lambda t: -t[1])[:12]:
    print(v, k)
