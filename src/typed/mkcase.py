"""Write a case file for gensolve.py --case CAND: the candidate rotated so that an antipodal (or most negative) pair
is X[0] = +e_z, X[1] ~ -e_z.   usage: mkcase.py CANDFILE OUT.npz"""
import sys
import numpy as np
z = np.load(sys.argv[1])
Y, E = z["Y"], float(z["E"])
G = Y @ Y.T
i, j = np.unravel_index(np.argmin(G), G.shape)
p = Y[i]
# rotation taking p to e_z
v = np.cross(p, [0, 0, 1.0]); s = np.linalg.norm(v); c = p[2]
if s < 1e-14:
    R = np.eye(3) if c > 0 else np.diag([1.0, -1.0, -1.0])
else:
    vx = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])
    R = np.eye(3) + vx + vx @ vx * ((1 - c) / s ** 2)
order = [i, j] + [k for k in range(len(Y)) if k not in (i, j)]
X = (Y @ R.T)[order]
np.savez(sys.argv[2], X=X, E=E)
print(f"N={len(Y)} E={E:.12f} pair ip={G[i, j]:.12f} heights:", np.round(np.sort(X[2:, 2])[::-1], 5).tolist())
