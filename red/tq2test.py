"""One solve of the model of tq2.py (degree per root group, share classes) with the barrier method.  Floating point.

    python tq2test.py THETA KEY KLAB KFREE SHARE [NAME=VALUE ...]
KEY: a pattern key of the enumeration, or star:<k> (the first k points of a breadth-first order of X*; then the
bookkeeping identity is checked on X* and on a random configuration).  KLAB, KFREE: degree of the kernels of the
labelled roots and of the free points.  SHARE: full or grp.  Options: stop=0 (no early decision), rounds, dh, L, ng, ngw.
"""
import json
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
for up in ("..", os.path.join("..", "..")):
    p = os.path.join(HERE, up, "src")
    if os.path.exists(os.path.join(p, "enum16.py")):
        sys.path.insert(0, p)
        ROOT = os.path.join(HERE, up)
import tq  # noqa: E402
import tq2  # noqa: E402
import tqb  # noqa: E402

opt, args = {}, []
for a in sys.argv[1:]:
    if "=" in a:
        k, v = a.split("=")
        opt[k] = float(v) if k in ("ngw",) else int(v)
    else:
        args.append(a)
theta, key, klab, kfree, share = args[0], args[1], int(args[2]), int(args[3]), args[4]
stop = opt.pop("stop", 1)
dh = opt.pop("dh", 6)
L = opt.pop("L", 16)
th = float(Fraction(theta))
cls = None
if key.startswith("star:"):
    sys.path.insert(0, HERE)
    import tqtest
    z = np.load(os.path.join(ROOT, "runs", "cand_d3_s1_N16.npz"))
    Y = z["Y"]
    G = Y @ Y.T
    deg = (G >= th).sum(axis=1) - 1
    order = tqtest.bfs_order(G, th, int(np.argmin(deg)))
    sizes, iv, cls = tqtest.cell_from_config(Y, order, int(key[5:]), th)
else:
    sizes, iv = tq.cell_of_key(key, th)
Kg = [klab if s == 1 else kfree for s in sizes]
m = tq2.TQ(sizes, iv, Kg=Kg, L=L, dh=dh, share=share)
print(f"cell: sizes {sizes}, {len(m.T)} triple types, {m.nvar} unknowns (kernels {sum(k * (k + 1) // 2 for _, k in m.psd_blocks()[:-L])}, shares {len(m.ih) * dh})", flush=True)
t0 = time.time()
kw = dict(opt)
if not stop:
    kw.update(stop_above=None, stop_below=None, margin=None)
r = tqb.run(m, log=lambda rec: print("  ", json.dumps({k: (round(v, 7) if isinstance(v, float) else v) for k, v in rec.items()}), flush=True), **kw)
vals = [round(h["val"], 5) for h in r["hist"]]
print(f"RESULT {key} Klab={klab} Kfree={kfree} share={share} dh={dh}: {r['status']}, value by round {vals}, last value {r['b']:+.6f}, safe {r['safe']:+.6f}, "
      f"{r['rounds']} rounds, {r.get('steps', 0)} steps, {r.get('rows', 0)} rows, {time.time() - t0:.0f} s", flush=True)
if cls is not None:
    for name, Z in (("X*", Y), ("random", None)):
        if Z is None:
            rng = np.random.default_rng(1)
            Z = rng.normal(size=(16, 3))
            Z /= np.linalg.norm(Z, axis=1, keepdims=True)
        Ec, bound, ssum, ksum, zsum = m.check_identity(m.x, Z, cls)
        print(f"identity on {name}: E = {Ec:.9f}; bound + slacks + kernel sum + zonal sum = {bound + ssum + ksum + zsum:.9f} "
              f"(slacks {ssum:.6f}, kernels {ksum:.6f}, zonal {zsum:.6f})", flush=True)
