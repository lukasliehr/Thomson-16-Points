"""Closed point with d labelled neighbours (ring adjacency r among them: none, path, cycle): least energy found, and the
bound at degree 4 if the pattern was solved in the enumeration."""
import sys, json, os
sys.path.insert(0, ".")
import enum16 as e
import enum16orc as o
sol = {}
for l in open("../rec/enum16/solves.jsonl"):
    r = json.loads(l)
    if r.get("theta", "2/5") == "2/5":
        sol[(r["key"], r["D"])] = r
for d in (2, 3, 4, 5, 6):
    for ring in ("none", "path", "cycle"):
        n = d + 1
        adj = [0] * n
        for i in range(1, n):
            adj[0] |= 1 << i; adj[i] |= 1
        pairs = [] if ring == "none" else [(i, i + 1) for i in range(1, d)] + ([(d, 1)] if ring == "cycle" and d >= 3 else [])
        for a, b in pairs:
            adj[a] |= 1 << b; adj[b] |= 1 << a
        if ring == "cycle" and d < 3: continue
        key = e.pkey(n, adj, 1)
        r = o.least_energy(key, starts=40)
        b4 = sol.get((key, 4)); b8 = sol.get((key, 8))
        print(f"closed point with {d} neighbours, {ring:5s} among them: {key:22s} least energy found {('%+.3f' % r['oracle']) if r['oracle'] is not None else 'none'}"
              f"   bound D4 {('%+.4f' % b4['b']) if b4 else '   -   '}   D8 {('%+.4f' % b8['b']) if b8 else '   -   '}", flush=True)
