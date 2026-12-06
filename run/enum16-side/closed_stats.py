"""Closed points of the kept states: how many, and the least number of neighbours of a closed point.  Bounds near E*."""
import sys, json, collections
sys.path.insert(0, ".")
import enum16 as e

def stats(path, field="k2", uniq=False):
    rows = [json.loads(l) for l in open(path)]
    keys = [r[field] for r in rows]
    if uniq:
        keys = sorted(set(keys))
    mind = collections.Counter(); ncl = collections.Counter()
    for k in keys:
        n, adj, cl = e.pat_of_key(k)
        c = [u for u in range(n) if (cl >> u) & 1]
        ncl[len(c)] += 1
        mind[min((e.popcount(adj[u]) for u in c), default=-1)] += 1
    N = len(keys)
    print(f"{path} ({'patterns' if uniq else 'states'}: {N}): least number of neighbours of a closed point: " +
          ", ".join(f"{d if d >= 0 else 'no closed point'}: {100 * v / N:.0f} %" for d, v in sorted(mind.items())) +
          " | closed points: " + ", ".join(f"{d}: {v}" for d, v in sorted(ncl.items())))

for a in sys.argv[1:]:
    if a.startswith("near:"):
        n = int(a[5:]); A = []; X = []
        for l in open("../rec/enum16/solves.jsonl"):
            r = json.loads(l)
            if r["D"] != 4 or r.get("theta", "2/5") != "2/5" or r["n"] != n or r["safe"] is None:
                continue
            if r["st"] == "A": A.append(r["safe"])
            elif r["b"] <= 10 and r["note"] != "inf": X.append(r["safe"])
        print(f"{n} points: not excluded {len(A)}, within 0.01 below E*: {100 * sum(1 for s in A if s >= -0.01) / len(A):.0f} %, within 0.02: {100 * sum(1 for s in A if s >= -0.02) / len(A):.0f} %; "
              f"excluded with a bounded value {len(X)}, within 0.02 above: {100 * sum(1 for s in X if s <= 0.02) / len(X):.0f} %, within 0.05: {100 * sum(1 for s in X if s <= 0.05) / len(X):.0f} %")
    else:
        p, u = (a[2:], True) if a.startswith("u:") else (a, False)
        stats(p, uniq=u)
