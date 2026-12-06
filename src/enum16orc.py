"""Least energy found in the cell of a pattern of the enumeration (constrained minimisation, SLSQP, geo16.cell_min):
an UPPER estimate of the true minimum of the cell.  It tells whether a pattern that the bound does not exclude contains a
configuration of low energy, or whether it survives only because the relaxation is weak.  Floating point; evidence only.

    python enum16orc.py [--starts 24] [--seed 0] KEY [KEY ...]         (prints one JSON line per key)
    python enum16orc.py --file KEYS.txt --out OUT.jsonl --procs 8       (one key per line)

Starts: X*, the second minimum and the low stationary points in random labellings (the labelled points of the pattern
are sent to a random point and a breadth-first walk around it), perturbed, and random configurations.
"""
import argparse
import json
import os
import sys
import time

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np

import enum16 as e
import geo16 as g

N = 16
THETA, TOP = float(__import__("fractions").Fraction(os.environ.get("ENUM16_THETA", "2/5"))), 0.76
_POOL = None


def pool():
    global _POOL
    if _POOL is None:
        Xs, X2 = g.load_candidate()
        P = [g.relax(Xs), g.relax(X2)]
        try:
            S = np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)
            P += [g.normalize(Z) for Z in S[:10]]
        except Exception:                                   # noqa
            pass
        _POOL = P
    return _POOL


def greedy_labels(X, n, adj, rng):
    """A labelling of the configuration X in which the labelled points 0..n-1 of the pattern sit near each other the way the
    pattern asks: point 0 at random, then each next point of the pattern at a free point of X that agrees with as many of
    its pairs (contact or not) to the points already placed as possible."""
    A = (X @ X.T) >= THETA
    np.fill_diagonal(A, False)
    order = e.near_order(n, adj, 0, int(rng.integers(n)))
    img = {}
    used = set()
    for i in order:
        best, bs = None, -1
        cand = [x for x in range(N) if x not in used]
        rng.shuffle(cand)
        for x in cand:
            s = sum(1 for j, y in img.items() if bool((adj[i] >> j) & 1) == bool(A[x, y]))
            if s > bs:
                best, bs = x, s
        img[i] = best
        used.add(best)
    perm = [img[i] for i in range(n)] + [x for x in range(N) if x not in used]
    return perm


def least_energy(key, starts=24, seed=0, maxiter=300):
    n, adj, closed = e.pat_of_key(key)
    lo, hi = -np.ones((N, N)), np.full((N, N), TOP)
    for a in range(n):
        for b in range(a + 1, n):
            if (adj[a] >> b) & 1:
                lo[a, b] = lo[b, a] = THETA
            else:
                hi[a, b] = hi[b, a] = THETA
        if (closed >> a) & 1:
            hi[a, n:] = THETA
            hi[n:, a] = THETA
    rng = np.random.default_rng(seed)
    P = pool()
    st = []
    for q in range(starts):
        Z = P[q % len(P)] if q % 4 != 3 else g.normalize(rng.normal(size=(N, 3)))
        perm = greedy_labels(Z, n, adj, rng)
        Y = Z[perm]
        if q >= len(P):
            Y = g.normalize(Y + 0.05 * rng.normal(size=Y.shape))
        st.append(Y)
    t0 = time.time()
    E, X = g.cell_min(lo, hi, st, maxiter=maxiter)
    return dict(key=key, n=n, ncl=e.popcount(closed), oracle=(E - g.ESTAR) if np.isfinite(E) else None, starts=starts,
                time_s=round(time.time() - t0, 1))


def _one(a):
    return least_energy(*a)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("keys", nargs="*")
    ap.add_argument("--file")
    ap.add_argument("--out")
    ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--starts", type=int, default=24)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    keys = list(a.keys)
    if a.file:
        keys += sorted({l.split()[0] for l in open(a.file) if l.strip()})
    if a.out and os.path.exists(a.out):
        have = {json.loads(l)["key"] for l in open(a.out) if l.strip()}
        keys = [k for k in keys if k not in have]
    out = open(a.out, "a") if a.out else sys.stdout
    tasks = [(k, a.starts, a.seed) for k in keys]
    if a.procs > 1:
        import multiprocessing as mp
        try:
            os.nice(19)
        except Exception:                                   # noqa
            pass
        with mp.get_context("fork").Pool(a.procs) as pl:
            for r in pl.imap_unordered(_one, tasks):
                out.write(json.dumps(r) + "\n")
                out.flush()
    else:
        for t in tasks:
            out.write(json.dumps(_one(t)) + "\n")
            out.flush()
