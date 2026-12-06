"""Is a fake cell excluded once its labelled geometry is confined?  (floating point; the typed bound of src/)

    python boxtest.py KEY D DELTA [DELTA ...]

Finds the configuration of least energy in the cell of the pattern KEY (enum16orc: an upper estimate of the minimum),
then solves the typed bound of degree D on the cell cut down to the box of half-width DELTA around that configuration
in the inner products of the LABELLED pairs (the pairs with free points keep their intervals).  DELTA = 9: the cell
itself.  If a box of moderate size around the best configuration is excluded, splitting the intervals of a cell is an
alternative to labelling more points.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
os.environ.setdefault("ENUM16_THETA", "3/10")
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import enum16orc as orc  # noqa: E402
import enum16solve as es  # noqa: E402
import geo16 as g  # noqa: E402
import tb2  # noqa: E402
import tbx  # noqa: E402
import tby  # noqa: E402

key, D = sys.argv[1], int(sys.argv[2])
deltas = [float(x) for x in sys.argv[3:]]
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
print(json.dumps(dict(key=key, least=E - g.ESTAR)), flush=True)


def _solve_clarabel(m, threads=1, tol_=1e-9, max_iter=200, verbose=False):
    return tb2.solve(m, 1, tol_, max_iter, "auto", verbose, (f"time_limit={es.TIME_LIMIT}",))


tbx.solve_clarabel = _solve_clarabel
for d in deltas:
    cfg = es.make_cfg(key, D, 12)
    w = []
    for a in range(n):
        for b in range(a + 1, n):
            l, h = max(lo[a, b], G[a, b] - d), min(hi[a, b], G[a, b] + d)
            cfg["pair_bounds"][f"{a},{b}"] = [repr(round(float(l), 6)), repr(round(float(h), 6))]
            w.append(h - l)
    rec, m, sol = tby.run(cfg, "clarabel", 1, 1e-9, 200)
    print(json.dumps(dict(key=key, D=D, delta=d, mean_width=round(float(np.mean(w)), 3), b=rec["minus_ref"], safe=rec["safe_minus_ref"], status=rec["status"],
                          solve_s=rec["solve_s"])), flush=True)
