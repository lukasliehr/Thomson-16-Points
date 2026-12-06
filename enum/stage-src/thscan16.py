"""Number of contact graphs on 16 vertices met by the sublevel sets {E <= E* + g, t_max <= top}, for several thresholds
theta at once (hard-wall walks started at all known stationary points below the level).  Sampling, evidence only.

usage: thscan16.py GLIST THETALIST OUT.json [chains=24] [steps=30000] [thin=25] [procs=4] [top=0.76]
"""
import sys, json, time, os
import numpy as np
import multiprocessing as mp
import geo16 as g
from bfs16 import gkey

N = 16


def chain(a):
    X0, Estar, gl, thetas, top, steps, thin, seed = a
    rng = np.random.default_rng(seed)
    X = X0.copy()
    sigma = 0.02
    out = {th: {} for th in thetas}
    near = {th: [] for th in thetas}
    acc = tot = 0
    burn = steps // 10
    for s in range(steps + burn):
        Y = X + sigma * rng.normal(size=X.shape)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        v = (Y @ Y.T)[g.IU]
        ok = v.max() <= top and float(np.sum((2 - 2 * v) ** -0.5)) <= Estar + gl
        tot += 1
        if ok:
            X = Y
            acc += 1
        if s < burn and s % 200 == 199:
            r = acc / tot
            sigma *= 1.3 if r > 0.35 else (0.75 if r < 0.25 else 1.0)
            acc = tot = 0
        if s >= burn and s % thin == 0:
            G = X @ X.T
            vv = G[g.IU]
            for th in thetas:
                A = G >= th
                np.fill_diagonal(A, False)
                k = gkey(A, [0] * N)
                out[th][k] = out[th].get(k, 0) + 1
                near[th].append(float(np.min(np.abs(vv - th))))
    return out, {th: float(np.median(near[th])) for th in thetas}


if __name__ == "__main__":
    gs = [float(x) for x in sys.argv[1].split(",")]
    thetas = [float(x) for x in sys.argv[2].split(",")]
    out = sys.argv[3]
    chains = int(sys.argv[4]) if len(sys.argv) > 4 else 24
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 30000
    thin = int(sys.argv[6]) if len(sys.argv) > 6 else 25
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 4
    top = float(sys.argv[8]) if len(sys.argv) > 8 else 0.76
    Xs, X2 = g.load_candidate()
    Xs = g.relax(Xs)
    Estar = g.energy(Xs)
    S = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)]
    res = {}
    with mp.Pool(procs) as pool:
        for gl in gs:
            t0 = time.time()
            starts = [Z for Z in S if g.energy(Z) <= Estar + 0.8 * gl and (Z @ Z.T)[g.IU].max() <= top] or [Xs]
            rs = pool.map(chain, [(starts[c % len(starts)], Estar, gl, thetas, top, steps, thin, 7907 * c + int(1e6 * gl)) for c in range(chains)])
            line = []
            res[gl] = {}
            for th in thetas:
                full = {}
                for o, _ in rs:
                    for k, c in o[th].items():
                        full[k] = full.get(k, 0) + c
                tot = sum(full.values())
                top1 = max(full.values()) / tot
                res[gl][th] = dict(graphs=len(full), once=sum(1 for c in full.values() if c == 1), share_of_most_frequent=top1)
                line.append(f"theta {th:.2f}: {len(full):5d} ({top1:.2f})")
            print(f"g={gl:.3f} ({len(starts)} starts, {time.time() - t0:.0f}s)  graphs (share of the most frequent):  " + "   ".join(line), flush=True)
            json.dump(dict(top=top, results={str(k): {str(t): v for t, v in d.items()} for k, d in res.items()}), open(out, "w"), indent=1)
