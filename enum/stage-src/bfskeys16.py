"""The sampler of bfs16.py with the patterns saved, so that other programs can test membership.

Same walks and chains as bfs16.py (hard-wall Metropolis walks in {E <= E* + g, t_max <= top}, `runs` random breadth-first
chains per sample).  For every level the invariants (bfs16.gkey) of the induced graphs on the first k labelled points are
written to OUT.json: results[g]["graphs"][k] = sorted list of keys, results[g]["full"] = keys of the graphs on 16 vertices.
The table printed is that of bfs16.py.

usage: bfskeys16.py GLIST OUT.json [chains=24] [steps=30000] [thin=25] [procs=4] [runs=3] [theta=0.40] [top=0.76]
Floating point, sampling; evidence only.
"""
import sys, json, time, os
import numpy as np
import multiprocessing as mp
import geo16 as g
import bfs16

N = 16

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
            rs = pool.map(bfs16.chain, jobs)
            recs = [r for ch in rs for r in ch]
            order = np.random.default_rng(5).permutation(len(recs))
            tab = {}
            keep = None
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
                keep = (full, p1)
            res[f"{gl:.3f}"] = dict(starts=len(starts), half=tab["half"], all=tab["all"], full=sorted(keep[0]),
                                    graphs={str(k): sorted(v) for k, v in keep[1].items()})
            a = tab["all"]; h = tab["half"]
            print(f"g={gl:.3f}: {a['records']} records from {len(starts)} starts, {a['full_graphs']} graphs on 16 vertices ({h['full_graphs']} in half); {time.time() - t0:.0f}s", flush=True)
            print("   k        : " + " ".join(f"{k:6d}" for k in range(4, N + 1)))
            print("   patterns : " + " ".join(f"{a['p3'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p3'].values())}")
            print("    (half)  : " + " ".join(f"{h['p3'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(h['p3'].values())}")
            print("   graph+cl : " + " ".join(f"{a['p2'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p2'].values())}")
            print("   graphs   : " + " ".join(f"{a['p1'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(a['p1'].values())}")
            print("    (half)  : " + " ".join(f"{h['p1'][k]:6d}" for k in range(4, N + 1)) + f"   sum {sum(h['p1'].values())}", flush=True)
            json.dump(dict(theta=theta, top=top, runs=runs, results=res), open(out, "w"))
