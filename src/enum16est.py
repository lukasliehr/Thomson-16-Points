"""Estimates from a thinned run of enum16run.py (--thin): numbers of kept states and of kept patterns per level, with the
spread over the four groups of seeds.  Floating point study; estimates, not counts.

    python enum16est.py BASEREC BASELEVEL THINREC [--root-mindeg]

States.  Every kept state of level L is live with the same probability p_L (enum16run.py), so  live / p_L  is unbiased.
Patterns.  A pattern (graph, closed points) of level L is shared by m kept states: the states (pattern, current point, first
point) that can be reached from the complete level BASELEVEL (they are all kept, because they have the same cell).  m is
computed for every live state by going backwards, and  sum over the live states of 1/m, divided by p_L,  is an unbiased
estimate of the number of kept patterns.
Graphs are not estimated this way (the other closed sets of a graph would need solves); the number of different graphs
among the live states is printed as it is.
Error: the live states come in four groups by the seed of level BASELEVEL they descend from; the standard error printed is
the spread of the four group estimates (it contains the clustering by ancestry, which a binomial error would miss).
"""
import glob
import json
import os
import sys

import enum16 as e


class Back:
    def __init__(self, exact, base, root_mindeg):
        self.exact, self.base, self.rm = exact, base, root_mindeg
        self.memo = {}

    def may_close(self, st):
        if not self.rm:
            return True
        n, adj, cl, v, root = st
        return v == root or not (cl >> root) & 1 or e.popcount(adj[v]) >= e.popcount(adj[root])

    def preds(self, st):
        out = e.predecessors(st)
        if self.rm:
            out = [x for x in out if x[0] == "e" or self.may_close(x[2])]
        return out

    def valid(self, key, st):
        v = self.memo.get(key)
        if v is None:
            if st[0] <= self.base:
                v = st[0] == self.base and key in self.exact
            else:
                v = any(self.valid(kp, cp) for _, kp, cp in self.preds(st))
            self.memo[key] = v
        return v

    def states_of_pattern(self, n, adj, cl):
        """Number of different reachable states with the pattern (n, adj, cl)."""
        seen = set()
        opn = [u for u in range(n) if not (cl >> u) & 1]
        for root in range(n):
            for v in (opn or [-1]):
                k4, cst = e.canon_state((n, tuple(adj), cl, v, root))
                if k4 in seen:
                    continue
                if self.valid(k4, cst):
                    seen.add(k4)
        return len(seen)


def state_of_key(k4):
    n, adj, cols = e.from_key(k4)
    cl = sum(1 << i for i, c in enumerate(cols) if c & 1)
    v = next((i for i, c in enumerate(cols) if c & 2), -1)
    root = next(i for i, c in enumerate(cols) if c & 4)
    return (n, tuple(adj), cl, v, root)


if __name__ == "__main__":
    baserec, base, thinrec = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    rm = "--root-mindeg" in sys.argv
    exact = {json.loads(l)["k4"] for l in open(os.path.join(baserec, f"states-L{base:02d}.jsonl"))}
    B = Back(exact, base, rm)
    print(f"{thinrec}: complete level {base} with {len(exact)} kept states" + ("; first point of least degree" if rm else ""))
    print("| level | live states | probability | kept states (estimate) | standard error | patterns (estimate) | standard error | states per pattern | "
          "different graphs among the live states |")
    print("|---|---|---|---|---|---|---|---|---|")
    for f in sorted(glob.glob(os.path.join(thinrec, "level-L*.json"))):
        row = json.load(open(f))
        k = row["level"]
        if "thin_prob" not in row:
            continue
        p = row["thin_prob"]
        rows = [json.loads(l) for l in open(os.path.join(thinrec, f"states-L{k:02d}.jsonl"))]
        gs = {1: [0, 0.0], 2: [0, 0.0], 3: [0, 0.0], 4: [0, 0.0]}
        mem = {}
        for r in rows:
            m = mem.get(r["k2"])
            if m is None:
                n, adj, cl = e.pat_of_key(r["k2"])
                m = mem[r["k2"]] = B.states_of_pattern(n, adj, cl)
            g = gs.setdefault(r.get("g", 0), [0, 0.0])
            g[0] += 1
            g[1] += 1.0 / max(m, 1)
        ns = sum(g[0] for g in gs.values())
        npat = sum(g[1] for g in gs.values())
        # four groups: each group is a quarter of the seeds, so a group estimates the total by 4 * (its sum) / p
        es = [4 * g[0] / p for q, g in sorted(gs.items()) if q in (1, 2, 3, 4)]
        ep = [4 * g[1] / p for q, g in sorted(gs.items()) if q in (1, 2, 3, 4)]

        def se(x):
            m = sum(x) / len(x)
            return (sum((y - m) ** 2 for y in x) / (len(x) - 1) / len(x)) ** 0.5
        print(f"| {k} | {ns} | {p:.3g} | {ns / p:,.0f} | {se(es):,.0f} | {npat / p:,.0f} | {se(ep):,.0f} | {ns / max(npat, 1e-9):.2f} | "
              f"{len({r['k1'] for r in rows})} |", flush=True)
