"""Numerical test of the rigidity inequality  min_Q |YQ - P|_F^2 <= |YY^T - PP^T|_F^2 / (2 (sqrt2 - 1) lambda_min(P^T P))."""
import os, sys
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(v, "1")
import numpy as np
sys.path.insert(0, os.path.expanduser("~/Extrapolation/N16/src"))
import mkinv16 as mi
c = mi.setup()
P = np.array(c["X"], float)
M = P.T @ P
print("P^T P =\n", np.round(M, 12), "\neigenvalues", np.linalg.eigvalsh(M), " 16/3 =", 16 / 3)
lam = np.linalg.eigvalsh(M)[0]
K = 1.0 / (2 * (np.sqrt(2) - 1) * lam)
print("constant: dist^2 <= K |YY^T - PP^T|_F^2 with K =", K, "; in pairs i<j: dist <= %.6f |G - G*|_2" % np.sqrt(2 * K))
rng = np.random.default_rng(0)
worst = 0.0
def dist2(Y):
    U, s, Vt = np.linalg.svd(Y.T @ P)           # Q = U Vt maximises tr(Q^T Y^T P)
    Q = U @ Vt
    return np.sum((Y @ Q - P) ** 2)
for trial in range(200000):
    sg = 10 ** rng.uniform(-6, 0.3)
    Y = P + sg * rng.normal(size=P.shape)
    Y /= np.linalg.norm(Y, axis=1)[:, None]
    if rng.random() < 0.3:                       # arbitrary rotation or reflection: must not matter
        Qr, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        Y = Y @ Qr
    lhs = dist2(Y)
    rhs = K * np.sum((Y @ Y.T - P @ P.T) ** 2)
    worst = max(worst, lhs / rhs)
print("largest ratio  dist^2 / (K |YY^T - PP^T|^2)  over 200,000 random configurations:", worst, "(must be <= 1)")
# first order: the ratio dist / |G - G*|_2 for tiny perturbations (compare with 0.433 = 1/2.3094)
best = 0.0
for trial in range(20000):
    Y = P + 1e-6 * rng.normal(size=P.shape)
    Y /= np.linalg.norm(Y, axis=1)[:, None]
    iu = np.triu_indices(16, 1)
    r = np.sqrt(dist2(Y)) / np.linalg.norm((Y @ Y.T - P @ P.T)[iu])
    best = max(best, r)
print("largest dist / |G - G*|_2 for random perturbations of size 1e-6: %.4f (first-order supremum 0.433; proved bound %.4f)" % (best, np.sqrt(2 * K)))
E = float(c["E"])
print("with the exact offset of the inner certificate on N+: sum (t - tau)^2 <= 4.5522e-10 / 0.003 = %.4e, |G - tau|_2 <= %.4e, dist <= %.4e, 1/250 = %.1e"
      % (4.5522e-10 / 0.003, np.sqrt(4.5522e-10 / 0.003), np.sqrt(2 * K) * np.sqrt(4.5522e-10 / 0.003), 1 / 250))
