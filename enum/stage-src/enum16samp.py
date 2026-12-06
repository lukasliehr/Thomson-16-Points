"""The sampler of bfs16.py with the chain rule of enum16.py: which states does a breadth-first chain meet in a sublevel set?
(the estimate of Section 3.5 of STRATEGY.md, made again for the chains that enum16run.py enumerates, so that the count
of a real run and the count of the sampler refer to the same families).  Floating point, sampling; evidence only.

Walks: hard-wall Metropolis walks in {E <= E* + g, t_max <= top} from the known stationary points below the level (the
walk of bfs16.py).  For every sample `runs` chains: a random first point; the current point gets its unlabelled contact
neighbours in random order, is closed when it has none, and the next current point is enum16.next_current.
Output: OUT.json with, for every level g and every number k of labelled points, the keys of the states
(graph, closed, current, first), of (graph, closed, current), of the patterns (graph, closed) and of the graphs.

usage: enum16samp.py GLIST OUT.json [chains=24] [steps=30000] [thin=25] [procs=4] [runs=3] [maxk=12]
"""
import json
import os
import sys
import time

import numpy as np
import multiprocessing as mp

import enum16 as e
import geo16 as g

N = 16
THETA, TOP = float(__import__("fractions").Fraction(os.environ.get("ENUM16_THETA", "2/5"))), 0.76


def chain_states(A, rng, maxk):
    """One chain through the contact graph A (bool matrix): list of (k, key4, key3, key2, key1) of all states met."""
    out = []
    root = int(rng.integers(N))
    lab = [root]
    pos = {root: 0}
    adj = [0]
    closed = 0
    v = 0
    while True:
        st = (len(lab), tuple(adj), closed, v, 0)
        out.append((len(lab),) + e.skey(st))
        if v < 0:
            rest = [x for x in range(N) if x not in pos]
            if not rest or len(lab) >= maxk:
                break
            w = int(rng.choice(rest))
            S = 0
            v = len(lab)
        else:
            x = lab[v]
            U = [y for y in np.nonzero(A[x])[0] if int(y) not in pos]
            if not U:
                closed |= 1 << v
                v = e.next_current(len(lab), adj, closed, 0)
                continue
            if len(lab) >= maxk:
                break
            w = int(rng.choice(U))
            S = 0
            for y in np.nonzero(A[w])[0]:
                if int(y) in pos:
                    S |= 1 << pos[int(y)]
        n = len(lab)
        adj = [a | (((S >> i) & 1) << n) for i, a in enumerate(adj)] + [S]
        pos[w] = n
        lab.append(w)
    return out


def walk(a):
    X0, Estar, gl, steps, thin, seed, runs, maxk = a
    rng = np.random.default_rng(seed)
    X = X0.copy()
    sigma = 0.02
    recs = []
    acc = tot = 0
    burn = steps // 10
    for s in range(steps + burn):
        Y = X + sigma * rng.normal(size=X.shape)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        v = (Y @ Y.T)[g.IU]
        ok = v.max() <= TOP and float(np.sum((2 - 2 * v) ** -0.5)) <= Estar + gl
        tot += 1
        if ok:
            X = Y
            acc += 1
        if s < burn and s % 200 == 199:
            r = acc / tot
            sigma *= 1.3 if r > 0.35 else (0.75 if r < 0.25 else 1.0)
            acc = tot = 0
        if s >= burn and s % thin == 0:
            A = (X @ X.T) >= THETA
            np.fill_diagonal(A, False)
            for _ in range(runs):
                recs.append(chain_states(A, rng, maxk))
    return recs


if __name__ == "__main__":
    gs = [float(x) for x in sys.argv[1].split(",")]
    out = sys.argv[2]
    chains = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 30000
    thin = int(sys.argv[5]) if len(sys.argv) > 5 else 25
    procs = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    runs = int(sys.argv[7]) if len(sys.argv) > 7 else 3
    maxk = int(sys.argv[8]) if len(sys.argv) > 8 else 12
    try:
        os.nice(19)
    except Exception:                                       # noqa
        pass
    Xs, X2 = g.load_candidate()
    Xs = g.relax(Xs)
    Estar = g.energy(Xs)
    try:
        S = np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)
        S = [g.normalize(Z) for Z in S]
    except Exception:                                       # noqa
        S = [Xs, g.relax(X2)]
    res = {}
    with mp.Pool(procs) as pool:
        for gl in gs:
            t0 = time.time()
            starts = [Z for Z in S if g.energy(Z) <= Estar + 0.8 * gl and (Z @ Z.T)[g.IU].max() <= TOP] or [Xs]
            jobs = [(starts[c % len(starts)], Estar, gl, steps, thin, 104729 * c + int(1e6 * gl), runs, maxk) for c in range(chains)]
            rs = pool.map(walk, jobs)
            recs = [r for ch in rs for r in ch]
            order = np.random.default_rng(5).permutation(len(recs))
            tab = {}
            for part, sel in (("half", order[:len(order) // 2]), ("all", order)):
                sets = [{k: set() for k in range(1, N + 1)} for _ in range(4)]
                for i in sel:
                    for (k, k4, k3, k2, k1) in recs[i]:
                        sets[0][k].add(k4); sets[1][k].add(k3); sets[2][k].add(k2); sets[3][k].add(k1)
                tab[part] = sets
            a, h = tab["all"], tab["half"]
            res[f"{gl:.3f}"] = dict(chains_sampled=len(recs), starts=len(starts),
                                    states={str(k): sorted(v) for k, v in a[0].items() if v}, gcv={str(k): sorted(v) for k, v in a[1].items() if v},
                                    patterns={str(k): sorted(v) for k, v in a[2].items() if v}, graphs={str(k): sorted(v) for k, v in a[3].items() if v},
                                    half={nm: {str(k): len(v) for k, v in h[q].items() if v} for q, nm in enumerate(("states", "gcv", "patterns", "graphs"))})
            print(f"g={gl:.3f}: {len(recs)} chains from {len(starts)} starts; {time.time() - t0:.0f}s", flush=True)
            ks = list(range(4, maxk + 1))
            print("   k                        : " + " ".join(f"{k:6d}" for k in ks))
            for q, nm in enumerate(("states (g, c, v, first)", "(graph, closed, current)", "patterns (graph, closed)", "graphs")):
                print(f"   {nm:25s}: " + " ".join(f"{len(a[q][k]):6d}" for k in ks))
                print(f"   {'  (half of the chains)':25s}: " + " ".join(f"{len(h[q][k]):6d}" for k in ks), flush=True)
            json.dump(dict(theta=THETA, top=TOP, runs=runs, results=res), open(out, "w"))
