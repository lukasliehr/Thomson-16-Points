"""Table of the graphs of a sample of samp30.py: least energy of the cell, edges, how often met, automorphisms.
usage (from src/): sampsum.py SAMP.json [max rows]"""
import json
import os
import sys

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):       # before numpy: one thread, or the
    os.environ.setdefault(_v, "1")                                             # linear algebra spins on every core
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import geo16 as g  # noqa: E402

d = json.load(open(sys.argv[1]))
mx = int(sys.argv[2]) if len(sys.argv) > 2 else 60
rows = sorted(((r["eps"], k) for k, r in d["graphs"].items() if r["eps"] is not None))
print(f"theta {d['theta']}, {len(d['graphs'])} graphs; levels {d['levels']}; {d['chains']} chains x {d['steps']} steps")
print("   eps      edges  first level  samples  wall-dist  aut  degrees                    key")
for eps, k in rows[:mx]:
    r = d["graphs"][k]
    n, adj, _ = e.pat_of_key(k)
    A = np.zeros((16, 16), bool)
    for i in range(16):
        for j in e.bits(adj[i]):
            A[i, j] = True
    na = len(g.automorphisms(A))
    lv = min(float(x) for x in r["count"])
    deg = "".join(str(x) for x in r["degrees"])
    print(f"   {eps:.4f}  {r['edges']:3d}    {lv:.2f}      {sum(r['count'].values()):7d}   {r['wall']:.4f}  {na:3d}  {deg}  {k}")
