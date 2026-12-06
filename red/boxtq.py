"""The sampled bound of high degree (tq.py, tqb.py) on a fake cell whose labelled geometry is confined to a box around
its configuration of least energy (as boxtest.py does for the typed bound of src/).  Floating point.

    python boxtq.py KEY K DELTA [rounds=6]
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
os.environ.setdefault("ENUM16_THETA", "3/10")
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import enum16orc as orc  # noqa: E402
import geo16 as g  # noqa: E402
import tq  # noqa: E402
import tqb  # noqa: E402

key, K, d = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 6
N = 16
n, adj, closed = e.pat_of_key(key)
TH, TOP = orc.THETA, orc.TOP
lo, hi = -np.ones((N, N)), np.full((N, N), TOP)
for a in range(n):
    for b in range(a + 1, n):
        if (adj[a] >> b) & 1:
            lo[a, b] = lo[b, a] = TH
        else:
            hi[a, b] = hi[b, a] = TH
    if (closed >> a) & 1:
        hi[a, n:] = TH
        hi[n:, a] = TH
rng = np.random.default_rng(0)
P = orc.pool()
st = []
for q in range(40):
    Z = P[q % len(P)] if q % 4 != 3 else g.normalize(rng.normal(size=(N, 3)))
    Y = Z[orc.greedy_labels(Z, n, adj, rng)]
    if q >= len(P):
        Y = g.normalize(Y + 0.05 * rng.normal(size=Y.shape))
    st.append(Y)
E, X = g.cell_min(lo, hi, st, maxiter=300)
G = X @ X.T
sizes, iv = tq.cell_of_key(key, TH)
for a in range(n):
    for b in range(a + 1, n):
        iv[(a, b)] = (max(lo[a, b], G[a, b] - d), min(hi[a, b], G[a, b] + d))
m = tq.TQ(sizes, iv, K=K, L=16, dh=6)
t0 = time.time()
r = tqb.run(m, rounds=rounds, stop_above=None, stop_below=None, margin=None)
print(json.dumps(dict(key=key, least=E - g.ESTAR, K=K, delta=d, vals=[round(h["val"], 5) for h in r["hist"]], safe=r["safe"], status=r["status"],
                      secs=round(time.time() - t0))), flush=True)
