"""How many contact graphs occur in the sublevel sets {E <= E* + g}?  (floating point, sampling; evidence only)

The proof for 11 points enumerates contact graphs (pairs with inner product >= theta) and excludes them by typed
three-point bounds; its cost is governed by the number of contact graphs, on k = 7..N of the points, that low-energy
configurations realize.  This program estimates these numbers for any N with the same procedure, so that N = 11 (known cost)
calibrates the others:  hard-wall Metropolis walks in {E <= E* + g, t_max <= tsep}, started at the minimizer; every `thin`
steps the contact graph of all N points and of `nsub` random k-subsets (k = 7..N-1) is recorded up to isomorphism
(invariant: colour refinement + spectrum; collisions are possible and would only lower the counts).

usage: graphs16.py N GLIST OUT.json [chains=48] [steps=40000] [thin=20] [procs=12] [nsub=4] [theta=auto] [tsep=auto]

Copy of graphs.py of the feasibility study with two more arguments (threshold of the contact graph, separation bound) and
the candidate file of this folder; with theta=auto and tsep=auto it is the same sampler, so that N = 16 can be compared with
the rows for N = 11, 13, 15 of FINDINGS.md.
"""
import sys, json, time, hashlib
import numpy as np
import multiprocessing as mp
import tp


def gkey(A):
    """Isomorphism invariant of a graph with boolean adjacency matrix A."""
    n = len(A)
    Af = A.astype(float)
    deg = A.sum(1)
    col = deg.astype(np.int64)
    for _ in range(3):
        sigs = [(int(col[i]), tuple(sorted(col[A[i]].tolist()))) for i in range(n)]
        rank = {s: r for r, s in enumerate(sorted(set(sigs)))}       # colours ranked by their signatures: canonical
        col = np.array([rank[s] for s in sigs], dtype=np.int64)
    ev = np.round(np.linalg.eigvalsh(Af), 6)
    tri = np.round(np.diag(Af @ Af @ Af)).astype(int)
    h = hashlib.blake2b(digest_size=12)
    h.update(np.sort(col).tobytes())
    h.update(np.sort(tri).tobytes())
    h.update((ev + 0.0).tobytes())
    return h.hexdigest()


def chain(a):
    N, X0, Estar, g, theta, tsep, steps, thin, seed, nsub = a
    rng = np.random.default_rng(seed)
    iu = np.triu_indices(N, 1)
    X = X0.copy()
    sigma = 0.02
    full, sub = {}, {k: set() for k in range(7, N)}
    acc, tot, nrec = 0, 0, 0
    maxd = 0.0
    G0 = X0 @ X0.T
    burn = steps // 10
    for s in range(steps + burn):
        Y = X + sigma * rng.normal(size=X.shape)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        G = Y @ Y.T
        v = G[iu]
        ok = v.max() <= tsep and float(np.sum((2 - 2 * v) ** -0.5)) <= Estar + g
        tot += 1
        if ok:
            X = Y
            acc += 1
        if s < burn and s % 200 == 199:          # tune the step during burn-in to an acceptance rate near 0.3
            r = acc / tot
            sigma *= 1.3 if r > 0.35 else (0.75 if r < 0.25 else 1.0)
            acc, tot = 0, 0
        if s >= burn and s % thin == 0:
            G = X @ X.T
            A = (G >= theta)
            np.fill_diagonal(A, False)
            k = gkey(A)
            full[k] = full.get(k, 0) + 1
            nrec += 1
            for kk in range(7, N):
                for _ in range(nsub):
                    idx = np.sort(rng.choice(N, kk, replace=False))
                    sub[kk].add(gkey(A[np.ix_(idx, idx)]))
    return full, {k: list(v) for k, v in sub.items()}, acc / max(tot, 1), sigma, nrec


if __name__ == "__main__":
    N = int(sys.argv[1])
    gs = [float(x) for x in sys.argv[2].split(",")]
    out = sys.argv[3]
    chains = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 40000
    thin = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 12
    nsub = int(sys.argv[8]) if len(sys.argv) > 8 else 4
    th_arg = sys.argv[9] if len(sys.argv) > 9 else "auto"
    ts_arg = sys.argv[10] if len(sys.argv) > 10 else "auto"
    z = np.load(f"../runs/cand_d3_s1_N{N}.npz")
    X0, Estar = z["Y"], float(z["E"])
    G = X0 @ X0.T
    v = np.sort(G[np.triu_indices(N, 1)])
    # threshold: middle of the widest gap of the inner products of the minimizer inside (-0.6, 0.5)
    cand = [(v[i + 1] - v[i], 0.5 * (v[i] + v[i + 1])) for i in range(len(v) - 1) if -0.6 < v[i] and v[i + 1] < 0.5]
    gap, theta = max(cand)
    lb, coef = tp.lp_bound(N, 3, 1.0)
    cut, _ = tp.lp_slack_cut(N, 3, 1.0, coef, Estar)
    if th_arg != "auto":
        theta = float(th_arg)
    if ts_arg != "auto":
        cut = float(ts_arg)
    nedge = int((v >= theta).sum())
    print(f"N={N} E*={Estar:.9f} theta={theta:.4f} (gap of X* {gap:.3f}) edges of X*: {nedge} of {len(v)}; tsep={cut:.4f}", flush=True)
    res = {}
    with mp.Pool(procs) as pool:
        for g in gs:
            t0 = time.time()
            jobs = [(N, X0, Estar, g, theta, cut, steps, thin, 7919 * c + int(1e6 * g), nsub) for c in range(chains)]
            rs = pool.map(chain, jobs)
            full = {}
            sub = {k: set() for k in range(7, N)}
            for f, sb, _, _, _ in rs:
                for k, c in f.items():
                    full[k] = full.get(k, 0) + c
                for k, lst in sb.items():
                    sub[int(k)].update(lst)
            nrec = sum(r[4] for r in rs)
            once = sum(1 for c in full.values() if c == 1)
            accs = float(np.mean([r[2] for r in rs]))
            res[g] = dict(graphs=len(full), seen_once=once, records=nrec, acceptance=accs,
                          sub={k: len(s) for k, s in sub.items()}, top=sorted(full.values(), reverse=True)[:5])
            print(f"g={g:.3f}: {len(full)} contact graphs on {N} vertices ({once} seen once) in {nrec} records; "
                  f"induced graphs on k points: " + " ".join(f"k{k}:{len(s)}" for k, s in sorted(sub.items()))
                  + f"; acceptance {accs:.2f}; {time.time() - t0:.0f}s", flush=True)
            json.dump(dict(N=N, theta=theta, tsep=cut, results=res), open(out, "w"), indent=1)
