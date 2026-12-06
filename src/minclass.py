"""Which configurations attain the minimum?  Classify the end points of many local minimizations by their inner products.
(floating point, evidence only)      usage: minclass.py D S N STARTS [tol]"""
import sys
import numpy as np
import conf

d, s, N, starts = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
tol = float(sys.argv[5]) if len(sys.argv) > 5 else 1e-8
res = [conf.one_start((N, d, s, 12345 + k)) for k in range(starts)]
Emin = min(r[0] for r in res)
cls = {}
for E, Y in res:
    if E - Emin > tol:
        cls.setdefault(("higher", round(E - Emin, 6)), []).append(Y)
        continue
    Yp, gn, ev = conf.newton_polish(Y, s, iters=60)
    G = Yp @ Yp.T
    v = np.round(np.sort(G[np.triu_indices(N, 1)]), 4) + 0.0
    cls.setdefault(tuple(v.tolist()), []).append((Yp, gn, np.sort(ev)[d * (d - 1) // 2]))
print(f"N={N} d={d} s={s:g}: minimum {Emin:.12f}; {len(cls)} classes among {starts} starts")
for k, lst in sorted(cls.items(), key=lambda kv: -len(kv[1])):
    if k[0] == "higher":
        print(f"  {len(lst):4d} x local minimum at +{k[1]}")
    else:
        vals, cnt = np.unique(np.array(k), return_counts=True)
        desc = " ".join(f"{a:+.4f}x{c}" for a, c in zip(vals, cnt))
        print(f"  {len(lst):4d} x inner products: {desc} | smallest Hessian eigenvalue mod rotations {lst[0][2]:.4f} (gradient {lst[0][1]:.1e})")
