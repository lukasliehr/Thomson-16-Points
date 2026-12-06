"""Diagnostic: distribution of the slack over the starting grid after one and after several rounds (floating point)."""
import sys, time
from fractions import Fraction
import numpy as np
import tq

key, K = sys.argv[1], int(sys.argv[2])
sizes, iv = tq.cell_of_key(key, 0.3)
m = tq.TQ(sizes, iv, K=K, L=16, dh=6)
t0 = time.time()
r = m.run(rounds=int(sys.argv[3]) if len(sys.argv) > 3 else 4, log=lambda rec: print("  ", {k: (round(v, 6) if isinstance(v, float) else v) for k, v in rec.items()}, flush=True))
print("result", round(r["b"], 5), round(r["safe"], 5), r["status"], round(time.time() - t0), "s")
S = []
for T in m.T:
    p = m.grid_points(T, 4, 4.0)
    s = m.slack(T, p, m.x)
    S.append(s)
    if T in (m.T[0], m.T[-1], m.T[len(m.T) // 2]):
        print("type", T, "n_T", m.nT[T], "points", len(p), "quantiles 0/1/5/25/50/75/100 %:", np.round(np.quantile(s, [0, .01, .05, .25, .5, .75, 1]), 5))
S = np.concatenate(S)
print("all types:", len(S), "points; quantiles 0/1/5/25/50/75/100 %:", np.round(np.quantile(S, [0, .01, .05, .25, .5, .75, 1]), 5))
for th in (1e-5, 1e-4, 1e-3, 3e-3, 1e-2, 2e-2):
    print(f"   share with slack below {th:g}: {np.mean(S < th):.3f}")
