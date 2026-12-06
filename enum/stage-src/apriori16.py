"""How much do the a priori conditions shrink the region that certificates have to cover?  (sampling; evidence only)

Conditions that hold for every configuration with E <= E* (hence for a minimizer), each a test of a single configuration:
  LP     soft packing: S(X) = sum_{i<j} s(t_ij) <= beta, s = f - h >= 0 the slack of the Delsarte-Yudin polynomial
         (numerical polynomial of degree 24 from tp.lp_bound; the owner's certified constants are Lambda_0 = 92.8231669,
         beta <= 0.0884884)
  U1     remove a point:   U_i <= E* - L_15,            L_15 = 80.638033 (certified three-point bound for 15 points)
  U2     remove two:       U_i + U_j - f(t_ij) <= E* - E_14,   E_14 = 69.30636329662642 (the theorem for 14 points)
  HOLE   add a point:      min_y sum_i 1/|y - x_i| >= L_17 - E*,   L_17 = 106.000732 (certified) or 106.03116 (owner's notes)
  TP     three-point slack budget: sum_T lam_0(T) <= E* - e_0 for the untyped solution of tp16.py (if a file is given)
and one that holds for minimizers only:
  PS     pair stability: t_max < 19/25.

Samples: (a) hard-wall walk uniform in {t_max <= 0.80}; (b) hard-wall walk uniform in {t_max <= 0.76, S <= beta}.
For each set: the share that passes each test and all tests, the excess energy and the sup-distance d* to X* (best
relabelling) of the survivors, and the number of contact graphs (theta = 0.40) among them.

usage: apriori16.py OUT.json [nchains=24] [steps=20000] [thin=200] [procs=3] [TPSOL.npz]
"""
import sys, json, os, time, itertools
import numpy as np
import multiprocessing as mp
import geo16 as g
import tp
from bfs16 import gkey

N = 16
E14 = 69.30636329662642
L15 = 80.638033
L17a, L17b = 106.000732, 106.03116
TOP_LP, TOP_PS = 0.80, 0.76
Xs, X2 = g.load_candidate()
Xs = g.relax(Xs)
Estar = g.energy(Xs)
lb, coef = tp.lp_bound(N, 3, 1.0, deg=24)
BETA = Estar - lb


def slack(v):
    return float(np.sum(tp.fpot(v, 1.0) - coef @ tp.gegen_norm(v, len(coef) - 1, 3)))


def walk(a):
    X0, kind, steps, thin, seed = a
    rng = np.random.default_rng(seed)
    X = X0.copy()
    sigma = 0.03
    out = []
    acc = tot = 0
    burn = steps // 5
    for s in range(steps + burn):
        Y = X + sigma * rng.normal(size=X.shape)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        v = (Y @ Y.T)[g.IU]
        ok = v.max() <= (TOP_LP if kind == "bulk" else TOP_PS)
        if ok and kind == "lp":
            ok = slack(v) <= BETA
        tot += 1
        if ok:
            X = Y
            acc += 1
        if s < burn and s % 200 == 199:
            r = acc / tot
            sigma *= 1.3 if r > 0.35 else (0.75 if r < 0.25 else 1.0)
            acc = tot = 0
        if s >= burn and (s - burn) % thin == thin - 1:
            out.append(X.copy())
    return out


def tests(a):
    X, tpsol = a
    G = X @ X.T
    v = G[g.IU]
    E = float(np.sum((2 - 2 * v) ** -0.5))
    U = g.potentials(X)
    P = (2 - 2 * G + np.eye(N)) ** -0.5
    np.fill_diagonal(P, 0)
    uu = (U[:, None] + U[None, :] - P)[g.IU].max()
    hole = g.hole_potential(X, nstart=24, seed=1)[0]
    r = dict(E=E - Estar, tmax=float(v.max()), S=slack(v), U1=float(U.max()), U2=float(uu), hole=float(hole))
    if tpsol is not None:
        K, tmax, lpdeg, x, e0 = tpsol
        m = tp.TP(N, K, 3, 1.0, -1.0, tmax, lpdeg)
        TR = np.array(list(itertools.combinations(range(N), 3)))
        p = np.sort(np.stack([G[TR[:, 0], TR[:, 1]], G[TR[:, 0], TR[:, 2]], G[TR[:, 1], TR[:, 2]]], axis=1), axis=1)
        if p[:, 2].max() <= tmax:
            A, b = m.rows(p[:, 0], p[:, 1], p[:, 2])
            r["TP"] = float(np.sum(A @ x + b))
        else:
            r["TP"] = float("inf")
    A = G >= 0.40
    np.fill_diagonal(A, False)
    r["graph"] = gkey(A, [0] * N)
    r["dstar"] = float(g.kabsch_match(Xs, X)[0])
    return r


if __name__ == "__main__":
    out = sys.argv[1]
    nch = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    thin = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    tpsol = None
    if len(sys.argv) > 6:
        z = np.load(sys.argv[6])
        tpsol = (int(z["K"]), float(z["tmax"]), int(z["lpdeg"]), z["x"], float(z["e"]))
    print(f"E* = {Estar:.12f}; LP bound (degree 24, numerical) E* - {BETA:.6f}; budgets: S <= {BETA:.5f}, U_i <= {Estar - L15:.4f}, "
          f"U_i + U_j - f <= {Estar - E14:.5f}, hole >= {L17a - Estar:.4f} ({L17b - Estar:.4f})" + (f", slack sum <= {Estar - tpsol[4]:.5f}" if tpsol else ""), flush=True)
    res = {}
    rng = np.random.default_rng(0)
    with mp.Pool(procs) as pool:
        for kind in ("bulk", "lp"):
            t0 = time.time()
            starts = []
            for c in range(nch):
                if kind == "bulk":
                    Y = g.normalize(rng.normal(size=(N, 3)))
                    for it in range(3000):                     # push apart until t_max <= 0.80
                        Gm = Y @ Y.T - 2 * np.eye(N)
                        i, j = np.unravel_index(np.argmax(Gm), Gm.shape)
                        if Gm[i, j] <= TOP_LP - 0.01:
                            break
                        d = Y[i] - Y[j]
                        Y[i] += 0.05 * d; Y[j] -= 0.05 * d
                        Y = g.normalize(Y)
                    starts.append(Y)
                else:
                    starts.append(Xs)
            confs = [X for ch in pool.map(walk, [(starts[c], kind, steps, thin, 1009 * c + (7 if kind == "lp" else 3)) for c in range(nch)]) for X in ch]
            rows = pool.map(tests, [(X, tpsol) for X in confs], chunksize=8)
            n = len(rows)
            ok = dict(PS=[r["tmax"] < TOP_PS for r in rows], LP=[r["S"] <= BETA for r in rows], U1=[r["U1"] <= Estar - L15 for r in rows],
                      U2=[r["U2"] <= Estar - E14 for r in rows], HOLE=[r["hole"] >= L17a - Estar for r in rows],
                      HOLEb=[r["hole"] >= L17b - Estar for r in rows])
            if tpsol:
                ok["TP"] = [r["TP"] <= Estar - tpsol[4] for r in rows]
            allk = [k for k in ok if k != "HOLEb"]
            al = np.all([ok[k] for k in allk], axis=0)
            nolp = np.all([ok[k] for k in allk if k != "LP"], axis=0)
            ex = np.array([r["E"] for r in rows])
            ds = np.array([r["dstar"] for r in rows])
            print(f"--- {kind}: {n} samples ({time.time() - t0:.0f}s); excess energy quantiles 1/50/99 %: {np.quantile(ex, [0.01, 0.5, 0.99]).round(3)}; "
                  f"d* quantiles: {np.quantile(ds, [0.01, 0.5, 0.99]).round(3)}; contact graphs: {len(set(r['graph'] for r in rows))}")
            print("    share passing: " + "  ".join(f"{k} {np.mean(v):.4f}" for k, v in ok.items()) + f"  | all but LP {np.mean(nolp):.4f} | all {np.mean(al):.4f}")
            print(f"    smallest S {min(r['S'] for r in rows):.4f}, 1 % quantile {np.quantile([r['S'] for r in rows], 0.01):.4f}; smallest max U {min(r['U1'] for r in rows):.4f}; "
                  f"largest hole potential {max(r['hole'] for r in rows):.4f}" + (f"; smallest slack sum {min(r['TP'] for r in rows):.4f}" if tpsol else ""))
            if al.any():
                print(f"    survivors of all tests: {int(al.sum())}; excess max {ex[al].max():.4f}, median {np.median(ex[al]):.4f}; d* max {ds[al].max():.3f}; "
                      f"contact graphs {len(set(r['graph'] for r, a_ in zip(rows, al) if a_))}")
            res[kind] = dict(n=n, share={k: float(np.mean(v)) for k, v in ok.items()}, all=float(np.mean(al)), rows=rows)
            json.dump(res, open(out, "w"))
