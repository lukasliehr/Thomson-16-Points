"""A second source for the forecast of F16: the kept states of the enumeration itself.

For every kept pattern of some levels of a run (rec/enum16/RUN/states-L<k>.jsonl) the energy is minimised on the cell
of the pattern (as enum16orc.py does), and the contact graph of the minimiser on all 16 points is looked up in a sample
of samp30.py.  A kept pattern whose cell reaches close to E* leads the enumeration to the graph of its minimiser; if
that graph is not in the sample, the walks have missed a graph of F16.  Constrained minimisation and sampling;
floating point; evidence only.

    ENUM16_THETA=3/10 python fromenum.py SAMP.json RUNREC LEVEL [LEVEL ...] [starts=40] [below=0.03]     (from src/)

Prints, for the patterns whose least energy is below `below`: the least energy, the rank and the least energy of the
graph of the minimiser in the sample, or NEW with its key.
"""
import json
import os
import sys

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import enum16orc as eo  # noqa: E402
import geo16 as g  # noqa: E402

N = 16


def least(key, starts, seed=0):
    n, adj, closed = e.pat_of_key(key)
    lo, hi = -np.ones((N, N)), np.full((N, N), eo.TOP)
    for a in range(n):
        for b in range(a + 1, n):
            if (adj[a] >> b) & 1:
                lo[a, b] = lo[b, a] = eo.THETA
            else:
                hi[a, b] = hi[b, a] = eo.THETA
        if (closed >> a) & 1:
            hi[a, n:] = eo.THETA
            hi[n:, a] = eo.THETA
    rng = np.random.default_rng(seed)
    P = eo.pool()
    st = []
    for q in range(starts):
        Z = P[q % len(P)] if q % 4 != 3 else g.normalize(rng.normal(size=(N, 3)))
        Y = Z[eo.greedy_labels(Z, n, adj, rng)]
        if q >= len(P):
            Y = g.normalize(Y + 0.05 * rng.normal(size=Y.shape))
        st.append(Y)
    return g.cell_min(lo, hi, st, maxiter=300)


def main():
    kw = dict(a.split("=") for a in sys.argv[1:] if "=" in a)
    pos = [a for a in sys.argv[1:] if "=" not in a]
    samp, rec, levels = pos[0], pos[1], [int(x) for x in pos[2:]]
    starts, below = int(kw.get("starts", 40)), float(kw.get("below", 0.03))
    S = json.load(open(samp))
    rows = sorted(((r["eps"], k) for k, r in S["graphs"].items() if r["eps"] is not None))
    rank = {k: (i, eps) for i, (eps, k) in enumerate(rows)}
    theta = S["theta"]
    assert abs(theta - eo.THETA) < 1e-12, "set ENUM16_THETA to the threshold of the sample"
    for L in levels:
        pats = sorted({json.loads(l)["k2"] for l in open(os.path.join(rec, f"states-L{L:02d}.jsonl"))})
        low = new = 0
        for key in pats:
            E, X = least(key, starts)
            if X is None or E - g.ESTAR > below:
                continue
            low += 1
            A = (X @ X.T) >= theta
            np.fill_diagonal(A, False)
            adj = [int(sum(1 << j for j in range(N) if A[i, j])) for i in range(N)]
            gk = e.canon(N, adj, [1] * N)[0]
            if gk in rank:
                print(f"level {L}  {key:46s} least {E - g.ESTAR:.4f}   graph of the minimiser: rank {rank[gk][0]:3d} of the sample (cell {rank[gk][1]:.4f})", flush=True)
            else:
                new += 1
                print(f"level {L}  {key:46s} least {E - g.ESTAR:.4f}   graph of the minimiser: NEW  {gk}", flush=True)
        print(f"level {L}: {len(pats)} kept patterns, {low} with a least energy below {below}, of them {new} whose graph is not in the sample", flush=True)


if __name__ == "__main__":
    main()
