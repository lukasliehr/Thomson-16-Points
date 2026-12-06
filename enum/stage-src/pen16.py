"""For which (delta, c) does the penalized energy  E_c = E - c sum_{pairs} (t - t*)^2  have its minimum over the box
B(G*, delta) at X*?  Constrained minimisation from X* and from points of the valley towards the T_d saddle (upper estimates
of the true minimum); and the ratio (E - E*) / |G - G*|_2^2 along the steepest-descent path from the saddle to X*.
Floating point; evidence only.     usage: pen16.py"""
import os
import numpy as np
from scipy.optimize import minimize
import geo16 as g

X, _ = g.load_candidate()
X = g.relax(X)
E0 = g.energy(X)
G0 = X @ X.T
IU = g.IU
N = 16
S = g.normalize(np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3))
dS, perm = g.kabsch_match(X, S)
S = S[perm]
# align S to X by Procrustes (rotation or reflection), then follow the gradient flow from S towards X*
U, _, Vt = np.linalg.svd(S.T @ X)
S = S @ (U @ Vt)
path = [S.copy()]
Y = g.normalize(S + 1e-3 * (X - S))
for it in range(4000):
    e, gr = g.energy_grad_flat(Y.ravel())
    Y = g.normalize(Y - 0.02 * gr.reshape(N, 3))
    if it % 40 == 0:
        path.append(Y.copy())
    if np.abs((Y @ Y.T - G0)[IU]).max() < 1e-4:
        break
print("valley from the saddle to X*:  sup-distance to G*,  E - E*,  |G - G*|_2^2,  ratio")
rows = []
for Y in path:
    d = (Y @ Y.T - G0)[IU]
    if np.abs(d).max() > 1e-3:
        rows.append((np.abs(d).max(), g.energy(Y) - E0, float(d @ d)))
for r in rows[::max(1, len(rows) // 14)]:
    print(f"   {r[0]:.4f}  {r[1]:.6f}  {r[2]:.5f}  {r[1] / r[2]:.5f}")


def pen_min(delta, c, starts):
    lo, hi = (G0 - delta)[IU], np.minimum(G0 + delta, 0.76)[IU]
    t0 = G0[IU]

    def fun(x):
        e, gr = g.energy_grad_flat(x)
        Xm = x.reshape(N, 3)
        nr = np.linalg.norm(Xm, axis=1, keepdims=True)
        Xn = Xm / nr
        Gm = Xn @ Xn.T
        D = Gm - G0
        np.fill_diagonal(D, 0)
        pen = c * float(np.sum(D[IU] ** 2))
        # gradient of sum_{i<j} (t_ij - t0)^2 = sum_i sum_j 2 D_ij d t_ij / d x_i, d t_ij/dx_i = (x_j - t_ij x_i)/|x_i|
        gp = 2 * (D @ Xn - np.sum(D * Gm, axis=1, keepdims=True) * Xn) / nr
        return e - pen, gr - c * gp.ravel()

    def cons(x):
        Xn = x.reshape(N, 3)
        Xn = Xn / np.linalg.norm(Xn, axis=1, keepdims=True)
        t = (Xn @ Xn.T)[IU]
        return np.concatenate([t - lo, hi - t])
    best = np.inf
    for Y in starts:
        r = minimize(fun, Y.ravel(), jac=True, method="SLSQP", constraints=[dict(type="ineq", fun=cons)], options=dict(maxiter=300, ftol=1e-13))
        if -min(cons(r.x).min(), 0) < 1e-7:
            best = min(best, r.fun)
    return best - E0


rng = np.random.default_rng(0)
# the other half of the valley (from the saddle to the second copy), in the labels of G*: the path relabelled by an
# automorphism of the contact graph that is not a symmetry
A = g.contact(X, 0.40)
sig = [p for p in g.automorphisms(A) if np.abs(G0[np.ix_(p, p)] - G0).max() > 1e-8][0]
inv = np.argsort(sig)
path2 = [Y[inv] for Y in path] + [Y[list(sig)] for Y in path]
import sys
big = len(sys.argv) > 1 and sys.argv[1] == "big"
print("least value of E_c - E* over B(G*, delta) (0 means: the minimum is X*):")
for delta in ((0.09, 0.10, 0.11, 0.12, 0.15) if big else (0.03, 0.04, 0.05, 0.06, 0.08, 0.10)):
    cand = path + path2
    cand = [Y for Y in cand if np.abs((Y @ Y.T - G0)[IU]).max() <= delta]
    cand.sort(key=lambda Y: -np.abs((Y @ Y.T - G0)[IU]).max())
    starts = [X] + cand[:10] + [g.normalize(X + 0.01 * rng.normal(size=X.shape)) for _ in range(3)]
    line = []
    for c in ((0.001, 0.002, 0.003, 0.004, 0.005, 0.006) if big else (0.006, 0.008, 0.01, 0.015, 0.02, 0.03, 0.04)):
        line.append(f"c={c}: {pen_min(delta, c, starts):+.2e}")
    print(f"  delta={delta}:  " + "  ".join(line), flush=True)
