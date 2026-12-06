"""Case file for gensolve.py --case CAND in any dimension: the most negative pair first (no rotation; PR typing only).
usage: mkcase4.py CANDFILE OUT.npz"""
import sys
import numpy as np
z = np.load(sys.argv[1])
Y, E = z["Y"], float(z["E"])
G = Y @ Y.T
i, j = np.unravel_index(np.argmin(G), G.shape)
order = [i, j] + [k for k in range(len(Y)) if k not in (i, j)]
np.savez(sys.argv[2], X=Y[order], E=E)
print(f"N={len(Y)} d={Y.shape[1]} E={E:.12f} pair ip={G[i, j]:.12f}")
