"""Composition of the kept family at a level: closed points, their degrees."""
import sys, json, collections
sys.path.insert(0, ".")
import enum16 as e
k = int(sys.argv[1]); rec = sys.argv[2]
pats = set(); graphs = set()
for l in open(f"{rec}/states-L{k:02d}.jsonl"):
    r = json.loads(l); pats.add(r["k2"]); graphs.add(r["k1"])
h = collections.Counter(); hm = collections.Counter(); he = collections.Counter()
for k2 in pats:
    n, adj, cl = e.pat_of_key(k2)
    nc = e.popcount(cl)
    md = min([e.popcount(adj[v]) for v in range(n) if (cl >> v) & 1], default=9)
    h[nc] += 1; hm[md] += 1
ne = collections.Counter(sum(e.popcount(a) for a in e.from_key(g)[1]) // 2 for g in graphs)
print(f"level {k}: {len(pats)} patterns, {len(graphs)} graphs")
print("  patterns by number of closed points:", dict(sorted(h.items())))
print("  patterns by least degree of a closed point (9 = none closed):", dict(sorted(hm.items())))
print("  graphs by number of edges:", dict(sorted(ne.items())))
open(f"{rec}/../../enum/pats-L{k:02d}.txt", "w").write("\n".join(sorted(pats)) + "\n")
open(f"{rec}/../../enum/graphs-L{k:02d}.txt", "w").write("\n".join(sorted(graphs)) + "\n")
