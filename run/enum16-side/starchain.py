"""The chain states that the candidate X* itself realizes (combinatorics only; no solve).

    python starchain.py [CFG=cfg/graph-star-k16-th033-D6.json] [--dump FILE]

A valid bound can never exclude the pattern of such a state, because X* lies in its cell: these states are in the kept
family of every enumeration, at every contact threshold between 0.0019 and 0.4725 (where the contact graph of X* is the
graph of 42 edges), and their number is the least size that a level can have.  A chain on X* is forced: from the current
point, add an unlabelled neighbour (in contact with all its labelled neighbours), or close the current point when it has
none left.  Printed: the number of states (graph, closed, current, first point) and of patterns (graph, closed) by the
number of labelled points, for a first point with 5 neighbours (the least degree of the graph: the chains of
--root-mindeg) and for a first point with 6 neighbours (these chains end when a point with 5 neighbours is to be closed
after the first point: the rule "wlog" of enum16run.py).

--dump FILE: the keys of these states and patterns are written to FILE (JSON: "states" and "patterns" by the number of
labelled points, for both kinds of first point together); starhit.py reads it.
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "src"))
import enum16 as e                                          # noqa: E402

dump = None
if "--dump" in sys.argv:
    i = sys.argv.index("--dump")
    dump = sys.argv[i + 1]
    del sys.argv[i:i + 2]
cfg = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "cfg", "graph-star-k16-th033-D6.json")
c = json.load(open(cfg))
G = [0] * 16
for k, v in c["pair_bounds"].items():
    a, b = map(int, k.split(","))
    if v[0] != "-1":
        G[a] |= 1 << b
        G[b] |= 1 << a
deg = [e.popcount(g) for g in G]
print(f"graph of X*: {sum(deg) // 2} edges, degrees {dict(sorted(collections.Counter(deg).items()))}")


def family(rootdeg, wlog):
    states, pats = collections.defaultdict(set), collections.defaultdict(set)
    allclosed = collections.Counter()
    seen = set()
    todo = [(e.START, (w,)) for w in range(16) if deg[w] == rootdeg]
    while todo:
        st, phi = todo.pop()
        n, adj, closed, v, root = st
        k4, _, k2, _ = e.skey(st)
        if (k4, phi) in seen:
            continue
        seen.add((k4, phi))
        states[n].add(k4)
        pats[n].add(k2)
        if v < 0:
            allclosed[n] += 1
            continue
        img = 0
        for w in phi:
            img |= 1 << w
        free = G[phi[v]] & ~img
        if free:
            for w in e.bits(free):
                S = 0
                for i, u in enumerate(phi):
                    if (G[w] >> u) & 1:
                        S |= 1 << i
                todo.append((e.extend_state(st, S), phi + (w,)))
        else:
            if wlog and v != root and (closed >> root) & 1 and e.popcount(adj[v]) < e.popcount(adj[root]):
                continue                                    # a point with fewer neighbours than the closed first point
            todo.append((e.close_state(st), phi))
    return states, pats, allclosed


ALLS, ALLP = collections.defaultdict(set), collections.defaultdict(set)
for rootdeg in sorted(set(deg)):
    st, pa, ac = family(rootdeg, True)
    for n in st:
        ALLS[n] |= st[n]
        ALLP[n] |= pa[n]
    print(f"first point with {rootdeg} neighbours: states by labelled points: " + ", ".join(f"{n}: {len(st[n])}" for n in sorted(st)))
    print(f"      patterns (graph, closed): " + ", ".join(f"{n}: {len(pa[n])}" for n in sorted(pa)))
    if ac:
        print(f"      chains that end with every point closed, by labelled points: {dict(ac)}")
if dump:
    json.dump({"cfg": os.path.basename(cfg), "states": {str(n): sorted(ALLS[n]) for n in sorted(ALLS)},
               "patterns": {str(n): sorted(ALLP[n]) for n in sorted(ALLP)}}, open(dump, "w"))
    print(f"keys written to {dump}")
