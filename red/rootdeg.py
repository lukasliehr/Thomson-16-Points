"""Kept states of a level by the number of contact neighbours of the first point of the chain (floating point records).

    python rootdeg.py STATES.jsonl [STATES.jsonl ...]

A state key k4 marks the first point with the colour bit 4 and closed points with the bit 1.  With --root-mindeg the
first point has the fewest neighbours of all points, so its degree (once it is closed) is the least degree of the
contact graph in that branch.  Printed per file: states by (degree of the first point, closed or not), and the least
degree of a closed point.
"""
import collections
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
import enum16 as e  # noqa: E402

for f in sys.argv[1:]:
    C, M = collections.Counter(), collections.Counter()
    n = 0
    for line in open(f):
        r = json.loads(line)
        k, adj, cols = e.from_key(r["k4"])
        root = [i for i, c in enumerate(cols) if c & 4]
        closed = [i for i, c in enumerate(cols) if c & 1]
        n += 1
        if root:
            C[(e.popcount(adj[root[0]]), bool(cols[root[0]] & 1))] += 1
        M[min((e.popcount(adj[i]) for i in closed), default=-1)] += 1
    print(f"{f}: {n} states")
    print("   first point (degree, closed): " + ", ".join(f"{d}{'c' if c else 'o'}: {v} ({100 * v / n:.0f} %)" for (d, c), v in sorted(C.items())))
    print("   least degree of a closed point (-1: none closed): " + ", ".join(f"{d}: {v} ({100 * v / n:.0f} %)" for d, v in sorted(M.items())))
