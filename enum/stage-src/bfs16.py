"""How many patterns does an enumeration along breadth-first chains meet?  (floating point, sampling; evidence only)

Route G enumerates contact patterns by adding one point at a time.  In the Lean proof for 11 points the added point is
arbitrary, so the families are closed under all induced subgraphs: a single graph on 16 vertices has up to 2^16 of them.
Here the chain is breadth-first: with labelled points p_1, ..., p_k and a set of "closed" labelled points (points all of
whose contact neighbours are labelled), let v be the first labelled point that is not closed; if some unlabelled point is
in contact with v, one such point is added (any of them), otherwise v becomes closed.  A pattern is the triple
(contact graph of the labelled points, set of closed points, current point v) up to isomorphism.  The cell of a pattern:
labelled pairs in [theta, top] or [-1, theta] as the graph says, the unlabelled points one class with [-1, theta] to the
closed points and [-1, top] to everything else.

The program samples the sublevel sets {E <= E* + g, t_max <= top} by hard-wall Metropolis walks from the known stationary
points below the level and records, for every sample, `runs` random breadth-first chains.  Output per level and per k: the
number of distinct patterns (graph, closed set, current point), of distinct (graph, closed set), and of distinct induced
graphs, after half and after all of the records (saturation).

usage: bfs16.py GLIST OUT.json [chains=24] [steps=30000] [thin=25] [procs=4] [runs=3] [theta=0.40] [top=0.76]
"""
import sys, json, time, hashlib, os
import numpy as np
import multiprocessing as mp
import geo16 as g

N = 16


def gkey(A, col0):
    """Isomorphism invariant of a vertex-coloured graph (colour refinement, triangle counts, spectrum of A + diag(colour))."""
    n = len(A)
    col = np.array(col0, dtype=np.int64)
    for _ in range(4):
        sigs = [(int(col[i]), tuple(sorted(col[A[i]].tolist()))) for i in range(n)]
        rank = {s: r for r, s in enumerate(sorted(set(sigs)))}
        col = np.array([rank[s] for s in sigs], dtype=np.int64)
    Af = A.astype(float)
    ev = np.round(np.linalg.eigvalsh(Af + np.diag(np.array(col0, float) * 0.37)), 6)
    tri = np.round(np.diag(Af @ Af @ Af)).astype(int)
    h = hashlib.blake2b(digest_size=12)
    h.update(np.sort(col).tobytes())
    h.update(np.sort(tri * 4 + np.array(col0)).tobytes())
    h.update((ev + 0.0).tobytes())
    return h.hexdigest()


def bfs_patterns(A, rng):
    """One random breadth-first chain: list of (k, key3, key2, key1)."""
    out = []
    root = int(rng.integers(N))
    lab, closed = [root], set()
    inlab = np.zeros(N, bool)
    inlab[root] = True
    while True:
        cur = next((v for v in lab if v not in closed), None)
        if cur is None:
            rest = np.nonzero(~inlab)[0]
            if len(rest) == 0:
                break
            w = int(rng.choice(rest))                  # another component
            lab.append(w); inlab[w] = True
        else:
            U = np.nonzero(A[cur] & ~inlab)[0]
            if len(U) == 0:
                closed.add(cur)
            else:
                w = int(rng.choice(U))
                lab.append(w); inlab[w] = True
        k = len(lab)
        idx = np.array(lab)
        sub = A[np.ix_(idx, idx)]
        cur2 = next((v for v in lab if v not in closed), None)
        c3 = [2 if v == cur2 else (1 if v in closed else 0) for v in lab]
        c2 = [1 if v in closed else 0 for v in lab]
        out.append((k, len(closed), gkey(sub, c3), gkey(sub, c2), gkey(sub, [0] * k)))
        if k == N and len(closed) == N:
            break
    return out


def chain(a):
    X0, Estar, gl, theta, top, steps, thin, seed, runs = a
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
            A = (X @ X.T) >= theta
            np.fill_diagonal(A, False)
            full = gkey(A, [0] * N)
            pats = []
            for _ in range(runs):
                pats += bfs_patterns(A, rng)
            recs.append((full, pats))
    return recs


if __name__ == "__main__":
    gs = [float(x) for x in sys.argv[1].split(",")]
    out = sys.argv[2]
    chains = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 30000
    thin = int(sys.argv[5]) if len(sys.argv) > 5 else 25
    procs = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    runs = int(sys.argv[7]) if len(sys.argv) > 7 else 3
    theta = float(sys.argv[8]) if len(sys.argv) > 8 else 0.40
    top = float(sys.argv[9]) if len(sys.argv) > 9 else 0.76
    Xs, X2 = g.load_candidate()
    Xs = g.relax(Xs)
    Estar = g.energy(Xs)
    try:
        S = np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)
        S = [g.normalize(Z) for Z in S]
    except Exception:
        S = [Xs, g.relax(X2)]
    res = {}
    with mp.Pool(procs) as pool:
        for gl in gs:
            t0 = time.time()
            starts = [Z for Z in S if g.energy(Z) <= Estar + 0.8 * gl and (Z @ Z.T)[g.IU].max() <= top] or [Xs]
            jobs = [(starts[c % len(starts)], Estar, gl, theta, top, steps, thin, 104729 * c + int(1e6 * gl), runs) for c in range(chains)]
            rs = pool.map(chain, jobs)
            recs = [r for ch in rs for r in ch]
            order = np.random.default_rng(5).permutation(len(recs))
            tab = {}
            for part, sel in (("half", order[:len(order) // 2]), ("all", order)):
                full = set()
                p3, p2, p1 = ({k: set() for k in range(1, N + 1)} for _ in range(3))
                for i in sel:
                    f, pats = recs[i]
                    full.add(f)
                    for (k, nc, k3, k2, k1) in pats:
                        p3[k].add(k3); p2[k].add(k2); p1[k].add(k1)
                tab[part] = dict(records=int(len(sel)), full_graphs=len(full), p3={k: len(v) for k, v in p3.items()},
                                 p2={k: len(v) for k, v in p2.items()}, p1={k: len(v) for k, v in p1.items()})
            res[gl] = dict(starts=len(starts), **tab)
            a = tab["all"]; h = tab["half"]
            print(f"g={gl:.3f}: {a['records']} records from {len(starts)} starts, {a['full_graphs']} graphs on 16 vertices ({h['full_graphs']} in half); {time.time() - t0:.0f}s", flush=True)
            print("   k        : " + " ".join(f"{k:6d}" for k in range(4, N + 1)))
            print("   patterns : " + " ".join(f"{a['p3'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p3'].values())}")
            print("    (half)  : " + " ".join(f"{h['p3'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(h['p3'].values())}")
            print("   graph+cl : " + " ".join(f"{a['p2'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p2'].values())}")
            print("   graphs   : " + " ".join(f"{a['p1'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p1'].values())}", flush=True)
            json.dump(dict(theta=theta, top=top, runs=runs, results=res), open(out, "w"), indent=1)
