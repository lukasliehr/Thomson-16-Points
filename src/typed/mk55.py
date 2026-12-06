"""Two regular pentagons on orthogonal great circles of S^3, a minimal pair (inner product cos 144) first."""
import numpy as np
P = [(np.cos(2 * np.pi * k / 5), np.sin(2 * np.pi * k / 5), 0, 0) for k in range(5)]
Q = [(0, 0, np.cos(2 * np.pi * k / 5), np.sin(2 * np.pi * k / 5)) for k in range(5)]
X = np.array([P[0], P[2], P[1], P[3], P[4]] + Q, dtype=float)
G = X @ X.T
E = float(np.sum(1.0 / (2 - 2 * G[np.triu_indices(10, 1)])))
np.savez("../../runs/cases/S3_N10_pent.npz", X=X, E=E)
print("E =", E, "pair ip =", G[0, 1])
