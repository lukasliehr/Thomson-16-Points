"""Slack budget of an untyped three-point solution (tp16.py):  E(X) = e_0 + sum_T lam_0(T) + (PSD terms),  lam_0 >= 0.
For a configuration with E <= E* the slack sum is at most Delta = E* - e_0.  This program evaluates the slack sum on
given configurations and on their k-point subsets: how much of the excess energy of a configuration does the slack carry,
and from which k on does a k-point subset of a high-energy configuration already exhaust the budget?
Floating point, sampled solution: evidence only.

usage: lam16.py SOL.npz [nsub=200]
"""
import sys, os, itertools
import numpy as np
import tp
import geo16 as g

sol = np.load(sys.argv[1])
nsub = int(sys.argv[2]) if len(sys.argv) > 2 else 200
K, tmax, lpdeg = int(sol["K"]), float(sol["tmax"]), int(sol["lpdeg"])
x = sol["x"]
e0 = float(sol["e"])
Estar = float(sol["Estar"])
Delta = Estar - e0
m = tp.TP(16, K, 3, 1.0, -1.0, tmax, lpdeg)
print(f"K={K} tmax={tmax} e_0 = E* - {Delta:.6f}; budget of the slack sum for E <= E*: {Delta:.6f}")
TR = np.array(list(itertools.combinations(range(16), 3)))


def lam(X):
    G = X @ X.T
    p = np.sort(np.stack([G[TR[:, 0], TR[:, 1]], G[TR[:, 0], TR[:, 2]], G[TR[:, 1], TR[:, 2]]], axis=1), axis=1)
    A, b = m.rows(p[:, 0], p[:, 1], p[:, 2])
    return A @ x + b


def report(name, confs, rng, show=6):
    rows = []
    for X in confs:
        X = g.normalize(X)
        E = g.energy(X)
        G = X @ X.T
        tm = G[g.IU].max()
        l = lam(X)
        rows.append((E - Estar, l.sum(), l.min(), l.max(), tm, l))
    rows.sort(key=lambda r: r[0])
    ex = np.array([r[0] for r in rows]); ls = np.array([r[1] for r in rows])
    print(f"--- {name}: {len(rows)} configurations; excess {ex.min():.4f} .. {ex.max():.4f}")
    share = ls / (ex + Delta)
    print(f"    slack sum / (E - e_0): min {share.min():.3f} median {np.median(share):.3f} max {share.max():.3f};  "
          f"slack sum > budget for {np.mean(ls > Delta) * 100:.1f} % ; smallest slack sum {ls.min():.5f} at excess {ex[np.argmin(ls)]:.4f}")
    for q in np.linspace(0, len(rows) - 1, min(show, len(rows))).astype(int):
        r = rows[q]
        print(f"      excess {r[0]:+.5f}  slack sum {r[1]:.5f} ({r[1] / (r[0] + Delta):.2f} of E - e_0)  min lam {r[2]:+.2e} max lam {r[3]:.4f}  tmax {r[4]:.3f}")
    # k-point subsets: fraction of subsets whose own triples exhaust the budget
    out = {}
    for k in (5, 6, 7, 8, 10, 12):
        fr = []
        for r in rows:
            L = np.zeros((16, 16, 16))
            L[TR[:, 0], TR[:, 1], TR[:, 2]] = r[5]
            cnt = 0
            for _ in range(nsub):
                S = np.sort(rng.choice(16, k, replace=False))
                s = L[np.ix_(S, S, S)].sum()
                cnt += s > Delta
            fr.append(cnt / nsub)
        out[k] = np.array(fr)
    print("    fraction of k-point subsets whose own slack sum exceeds the budget (mean over configurations; share of configurations with ALL sampled subsets over budget):")
    print("      " + "  ".join(f"k={k}: {out[k].mean():.3f} ({np.mean(out[k] == 1.0):.2f})" for k in out))
    return rows


rng = np.random.default_rng(1)
X, X2 = g.load_candidate()
base = os.path.expanduser("~/N16/runs/")
report("X*", [X], rng)
report("second minimum", [X2], rng)
for name in ("stationary_low.npy", "lowE_configs.npy", "samples_cap_0.05.npy", "samples_cap_0.1.npy", "samples_cap_0.3.npy", "samples_cap_1.npy"):
    try:
        S = np.load(base + name).reshape(-1, 16, 3)
    except Exception as e:
        print(name, "not readable", e)
        continue
    if len(S) > 300:
        S = S[rng.choice(len(S), 300, replace=False)]
    report(name, S, rng)
# hard-wall samples of the bulk {t_max <= tmax}: random starts relaxed a little
conf = []
for s in range(60):
    Y = g.normalize(rng.normal(size=(16, 3)))
    for it in range(4000):
        Z = g.normalize(Y + 0.03 * rng.normal(size=Y.shape))
        if (Z @ Z.T)[g.IU].max() <= max((Y @ Y.T)[g.IU].max(), tmax):
            Y = Z
    if (Y @ Y.T)[g.IU].max() <= tmax:
        conf.append(Y)
if conf:
    report(f"random configurations with t_max <= {tmax}", conf, rng)
