"""Which graphs on 16 vertices will the enumeration leave at the contact threshold theta?  A forecast by sampling.

The enumeration ends with the list F16 of graphs whose whole cell (edges in [theta, top], other pairs in [-1, theta]) the
bound of degree 6 does not exclude.  A graph can only be in that list if its cell holds a configuration whose energy is
within the gap of the bound of E*.  This program samples the sublevel sets {E <= E* + g, t_max <= top} by hard-wall
Metropolis walks from the known stationary points (as bfs16.py and thscan16.py do), records the contact graph of every
sample, and then minimises the energy on the cell of every graph that was met (constrained minimisation from its lowest
samples): the least energy found is an UPPER estimate of the minimum of the cell, and the list of graphs is a LOWER
estimate of the graphs whose cells reach below a level (walks undercount: 3.5 of STRATEGY.md).  Floating point, sampling;
evidence only.

    python samp30.py OUT.json [levels=0.01,0.02,0.03,0.05,0.08,0.12] [theta=3/10] [chains=48] [steps=40000] [thin=20] [procs=8]

OUT.json: for every graph its key (the pattern key of enum16.py with every point closed: what enum16solve.py takes), the
number of samples at each level, the least energy found in its cell minus E* ("eps"), the minimiser in the labels of
the key, the number of edges and the smallest distance of a pair of the minimiser from the wall theta.
"""
import json
import os
import sys
import time
from fractions import Fraction as F

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import multiprocessing as mp

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))   # run it from src/
import enum16 as e  # noqa: E402
import geo16 as g  # noqa: E402

N = 16
TOP = 0.76


def canon_of(A):
    adj = [int(sum(1 << j for j in range(N) if A[i, j])) for i in range(N)]
    return e.canon(N, adj, [1] * N)                 # every point closed: the key of the level-16 pattern


def chain(a):
    X0, Estar, gl, theta, steps, thin, seed = a
    rng = np.random.default_rng(seed)
    X = X0.copy()
    Ecur = g.energy(X)
    sigma = 0.02
    raw = {}
    acc = tot = 0
    burn = steps // 10
    for s in range(steps + burn):
        Y = X + sigma * rng.normal(size=X.shape)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        v = (Y @ Y.T)[g.IU]
        Ey = float(np.sum((2 - 2 * v) ** -0.5))
        tot += 1
        if v.max() <= TOP and Ey <= Estar + gl:
            X, Ecur = Y, Ey
            acc += 1
        if s < burn and s % 200 == 199:
            r = acc / tot
            sigma *= 1.3 if r > 0.35 else (0.75 if r < 0.25 else 1.0)
            acc = tot = 0
        if s >= burn and s % thin == 0:
            code = ((X @ X.T)[g.IU] >= theta).tobytes()
            r = raw.get(code)
            if r is None:
                raw[code] = [1, Ecur, X.copy()]
            else:
                r[0] += 1
                if Ecur < r[1]:
                    r[1], r[2] = Ecur, X.copy()
    out = {}
    for code, (cnt, Em, Xm) in raw.items():
        A = np.zeros((N, N), bool)
        A[g.IU] = np.frombuffer(code, dtype=bool)
        A |= A.T
        key, order = canon_of(A)
        Xc = Xm[order]
        r = out.get(key)
        if r is None:
            out[key] = [cnt, Em, Xc]
        else:
            r[0] += cnt
            if Em < r[1]:
                r[1], r[2] = Em, Xc
    return out


def cell_bounds(key, theta):
    n, adj, _ = e.pat_of_key(key)
    lo = np.full((N, N), -1.0)
    hi = np.full((N, N), theta)
    for i in range(N):
        for j in e.bits(adj[i]):
            lo[i, j], hi[i, j] = theta, TOP
    return lo, hi


def oracle(a):
    key, theta, starts, seed = a
    rng = np.random.default_rng(seed)
    lo, hi = cell_bounds(key, theta)
    S = []
    for X in starts:
        X = np.asarray(X)
        S.append(X)
        for sg in (0.01, 0.03, 0.06):
            S.append(g.normalize(X + sg * rng.normal(size=X.shape)))
    E, X = g.cell_min(lo, hi, S)
    if X is None:
        return key, None, None, None
    v = (X @ X.T)[g.IU]
    return key, E, X.tolist(), float(np.min(np.abs(v - theta)))


if __name__ == "__main__":
    out = sys.argv[1]
    levels = [float(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "0.01,0.02,0.03,0.05,0.08,0.12").split(",")]
    theta = float(F(sys.argv[3])) if len(sys.argv) > 3 else 0.3
    chains = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 40000
    thin = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 8
    Xs, X2 = g.load_candidate()
    Xs = g.relax(Xs)
    Estar = g.energy(Xs)
    S = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)]
    graphs = {}
    with mp.Pool(procs) as pool:
        for gl in levels:
            t0 = time.time()
            starts = [Z for Z in S if g.energy(Z) <= Estar + 0.8 * gl and (Z @ Z.T)[g.IU].max() <= TOP] or [Xs]
            rs = pool.map(chain, [(starts[c % len(starts)], Estar, gl, theta, steps, thin, 7907 * c + int(1e6 * gl)) for c in range(chains)])
            met = set()
            for o in rs:
                for key, (cnt, Em, Xc) in o.items():
                    met.add(key)
                    r = graphs.setdefault(key, dict(count={}, emin=Em, X=[Xc]))
                    r["count"][str(gl)] = r["count"].get(str(gl), 0) + cnt
                    if Em < r["emin"]:
                        r["emin"] = Em
                        r["X"].insert(0, Xc)
                    elif len(r["X"]) < 3:
                        r["X"].append(Xc)
            print(f"level {gl:.3f}: {len(starts)} starts, {len(met)} graphs at this level, {len(graphs)} in all ({time.time() - t0:.0f} s)", flush=True)
        t0 = time.time()
        res = pool.map(oracle, [(key, theta, r["X"][:3], i) for i, (key, r) in enumerate(graphs.items())])
    rows = {}
    for key, E, X, wall in res:
        r = graphs[key]
        n, adj, _ = e.pat_of_key(key)
        rows[key] = dict(count=r["count"], sample_min=r["emin"] - Estar, eps=None if E is None else E - Estar, X=X, wall=wall,
                         edges=sum(e.popcount(a) for a in adj) // 2, degrees=sorted(e.popcount(a) for a in adj))
    print(f"least energies of {len(rows)} cells ({time.time() - t0:.0f} s)", flush=True)
    json.dump(dict(theta=theta, top=TOP, levels=levels, chains=chains, steps=steps, thin=thin, Estar=Estar, graphs=rows), open(out, "w"))
    eps = sorted((r["eps"], k) for k, r in rows.items() if r["eps"] is not None)
    for lv in (0.005, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.08, 0.10, 0.12, 0.15):
        print(f"   graphs whose cell has a least energy within {lv:.3f} of E*: {sum(1 for x, _ in eps if x <= lv)}")
    print("   lowest:", " ".join(f"{x:.4f}" for x, _ in eps[:30]))
