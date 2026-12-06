"""One solve of the sampled three-point bound with the barrier method (tqb.py).  Floating point.

    python tqbtest.py THETA KEY K [L=16] [DH=6] [NAME=VALUE ...]      options of tqb.run (rounds, ng, ngw, nrand, maxadd, gamma)
    stop=0 switches the early decisions off (the program is then solved to the last gap of the list).
"""
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
for up in ("..", os.path.join("..", "..")):
    p = os.path.join(HERE, up, "src")
    if os.path.exists(os.path.join(p, "enum16.py")):
        sys.path.insert(0, p)
import tq  # noqa: E402
import tqb  # noqa: E402

opt, args = {}, []
for a in sys.argv[1:]:
    if "=" in a:
        k, v = a.split("=")
        opt[k] = float(v) if k in ("ngw", "rho", "g0", "restart") else int(v)
    else:
        args.append(a)
theta, key, K = args[0], args[1], int(args[2])
L = int(args[3]) if len(args) > 3 else 16
dh = int(args[4]) if len(args) > 4 else 6
stop = opt.pop("stop", 1)
verbose = opt.pop("verbose", 0)
sizes, iv = tq.cell_of_key(key, float(Fraction(theta)))
m = tq.TQ(sizes, iv, K=K, L=L, dh=dh)
print(f"cell: sizes {sizes}, {len(m.T)} triple types, {m.nvar} unknowns", flush=True)
t0 = time.time()
kw = dict(opt)
if "g0" in kw:
    g0 = kw.pop("g0")
    kw["gaps"] = (g0, min(g0, 1e-4), min(g0, 2e-5))
if not stop:
    kw.update(stop_above=None, stop_below=None)
if verbose:
    kw["steplog"] = lambda r: print("      ", {k: (float(f"{v:.6g}") if isinstance(v, float) else v) for k, v in r.items()}, flush=True)
r = tqb.run(m, log=lambda rec: print("  ", json.dumps({k: (round(v, 7) if isinstance(v, float) else v) for k, v in rec.items()}), flush=True), **kw)
print(f"RESULT {key} K={K}: {r['status']}, value - E* = {r['b']:+.6f}, safe {r['safe']:+.6f}, {r['rounds']} rounds, {r.get('steps', 0)} Newton steps, "
      f"{r.get('rows', 0)} rows, {time.time() - t0:.0f} s", flush=True)
