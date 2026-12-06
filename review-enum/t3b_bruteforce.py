"""Reviewer's test T3b: ground truth for the stand-in runs of T3 (rules in place of the solver).

    python3 t3b_bruteforce.py OUT_DIR NPTS [--D2]

Every graph on NPTS vertices is taken as the contact graph of a "configuration"; it is "not excluded" if the rule does
not exclude the pattern (graph, every point closed).  The rules are monotone under sub-patterns, so every pattern that a
chain on such a graph realizes is not excluded either, and by the chain argument (Section 3.3, with a first point of
least degree) the graph must be the graph of a kept state of the last level with every point closed.  This script
enumerates ALL labelled graphs on NPTS vertices, keeps those that are not excluded, and compares their isomorphism
classes with the graphs that the driver left in OUT_DIR (run by t3_stub.py with the same options).
"""
import itertools
import os
import sys

import rv

out, NP = sys.argv[1], int(sys.argv[2])
two = "--D2" in sys.argv
pairs = [(i, j) for i in range(NP) for j in range(i + 1, NP)]
full = (1 << NP) - 1


def rule1(n, adj, cl):
    for v in range(n):
        nb = list(rv.bits(adj[v]))
        d = len(nb)
        if d >= 6 or ((cl >> v) & 1 and d <= 2):
            return True
        for a in range(d):
            for b in range(a + 1, d):
                for c in range(b + 1, d):
                    x, y, z = nb[a], nb[b], nb[c]
                    if (adj[x] >> y) & 1 and (adj[x] >> z) & 1 and (adj[y] >> z) & 1:
                        return True
                    for e_ in range(c + 1, d):
                        q = [x, y, z, nb[e_]]
                        if all(not (adj[s] >> t) & 1 for s in q for t in q if s != t):
                            return True
    return False


def rule2(n, adj, cl):
    for v in range(n):
        if (cl >> v) & 1 and rv.popcount(adj[v]) == 3:
            for w in rv.bits(adj[v]):
                if (cl >> w) & 1 and rv.popcount(adj[w]) == 3:
                    return True
    return False


truth = rv.Index()
nlab = 0
for mask in range(1 << len(pairs)):
    adj = [0] * NP
    for b, (i, j) in enumerate(pairs):
        if (mask >> b) & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    # quick necessary conditions of the rule with every point closed: all degrees between 3 and 5
    if any(not 3 <= rv.popcount(a) <= 5 for a in adj):
        continue
    if rule1(NP, adj, full) or (two and rule2(NP, adj, full)):
        continue
    nlab += 1
    truth.add(NP, adj, [0] * NP, mask)
drv = rv.Index()
for k4, (n, adj, cl, v, root), jr in rv.load_states(os.path.join(out, f"states-L{NP:02d}.jsonl")):
    if v < 0:
        drv.add(n, adj, [0] * n, k4)
missing = 0
for inv, lst in truth.b.items():
    for adjB, colB, rankB, pl in lst:
        if drv.get(NP, adjB, colB) is None:
            missing += 1
            print("NOT IN THE FINAL LIST OF THE DRIVER:", adjB)
extra = 0
for inv, lst in drv.b.items():
    for adjB, colB, rankB, pl in lst:
        if truth.get(NP, adjB, colB) is None:
            extra += 1
print(f"{NP} points: {nlab} labelled graphs are not excluded, {truth.count} up to isomorphism; the driver's final list has {drv.count} graphs; "
      f"missing from the driver's list: {missing}; in the driver's list but excluded: {extra}")
