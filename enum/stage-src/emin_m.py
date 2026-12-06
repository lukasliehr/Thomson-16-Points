"""Least energy among configurations whose smallest inner product equals m (floating point, local optimization from
random starts: an upper estimate of the true class minimum; evidence only).

The first two points are fixed with inner product m; all other inner products are constrained to be >= m.
usage: emin_m.py D S N MLIST [starts=60]
"""
import sys
import numpy as np
from scipy.optimize import minimize

d, s, N = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
ms = [float(x) for x in sys.argv[4].split(",")]
starts = int(sys.argv[5]) if len(sys.argv) > 5 else 60
iu = np.triu_indices(N, 1)


def points(z, m):
    P = np.zeros((N, d))
    P[0, 0] = 1.0
    P[1, 0], P[1, 1] = m, np.sqrt(max(0.0, 1 - m * m))
    Y = z.reshape(N - 2, d)
    P[2:] = Y / np.linalg.norm(Y, axis=1, keepdims=True)
    return P


def energy(z, m):
    P = points(z, m)
    return float(np.sum((2 - 2 * (P @ P.T)[iu]) ** (-0.5 * s)))


def cons(z, m):
    P = points(z, m)
    return (P @ P.T)[iu][1:] - m            # all pairs but the first


rng = np.random.default_rng(1)
for m in ms:
    best = (np.inf, None)
    for k in range(starts):
        z0 = rng.normal(size=(N - 2) * d)
        r = minimize(energy, z0, args=(m,), method="SLSQP", constraints=[dict(type="ineq", fun=cons, args=(m,))],
                     options=dict(maxiter=500, ftol=1e-13))
        if r.success and cons(r.x, m).min() > -1e-9 and r.fun < best[0]:
            best = (r.fun, r.x)
    P = points(best[1], m)
    v = np.sort((P @ P.T)[iu])
    print(f"m={m:+.3f}  least energy found {best[0]:.9f}   inner products: " + " ".join(f"{x:+.3f}" for x in v[:8]) + " ...", flush=True)
