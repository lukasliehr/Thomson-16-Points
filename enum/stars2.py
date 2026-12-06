"""Closed point with d labelled neighbours at the contact threshold ENUM16_THETA: least energy found; bounds at degree D."""
import sys, json, os
sys.path.insert(0, ".")
import enum16 as e
import enum16orc as o
import enum16solve as es
Ds = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 and sys.argv[1] else []
dl = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [2, 3, 4, 5]
print("contact threshold", es.THETA, flush=True)
for d in dl:
    for ring in ("none", "one", "path", "cycle"):
        n = d + 1
        adj = [0] * n
        for i in range(1, n):
            adj[0] |= 1 << i; adj[i] |= 1
        if ring == "none": pairs = []
        elif ring == "one": pairs = [(1, 2)]
        else: pairs = [(i, i + 1) for i in range(1, d)] + ([(d, 1)] if ring == "cycle" else [])
        if (ring == "cycle" and d < 3) or (ring == "one" and d < 3): continue
        for a, b in pairs:
            adj[a] |= 1 << b; adj[b] |= 1 << a
        key = e.pkey(n, adj, 1)
        r = o.least_energy(key, starts=40)
        bs = []
        for D in Ds:
            s = es.solve((key, D, 12, 1e-8, "star"))
            bs.append(f"D{D} {s['b']:+.4f} ({s['solve_s']:.0f}s)")
        print(f"closed point with {d} neighbours, {ring:5s} among them: {key:22s} least energy found {('%+.3f' % r['oracle']) if r['oracle'] is not None else 'none  '}   " + "  ".join(bs), flush=True)
