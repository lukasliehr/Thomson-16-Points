"""Two equilateral triangles on orthogonal great circles of S^3 (candidate B for six points)."""
import numpy as np
P = [(np.cos(2 * np.pi * k / 3), np.sin(2 * np.pi * k / 3), 0, 0) for k in range(3)]
Q = [(0, 0, np.cos(2 * np.pi * k / 3), np.sin(2 * np.pi * k / 3)) for k in range(3)]
X = np.array(P + Q, dtype=float)
G = X @ X.T
E = float(np.sum(1.0 / (2 - 2 * G[np.triu_indices(6, 1)])))
np.savez("../../runs/cases/S3_N6_tri.npz", X=X, E=E)
print("E =", E)
