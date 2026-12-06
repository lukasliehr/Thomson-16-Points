"""Case file with the antipodal pairs first: X = [pair 1, pair 2, ..., other points].  usage: mkpairs.py CANDFILE OUT.npz"""
import sys
import numpy as np
z = np.load(sys.argv[1])
Y, E = z["Y"], float(z["E"])
G = Y @ Y.T
N = len(Y)
pairs = [(i, j) for i in range(N) for j in range(i + 1, N) if G[i, j] < -0.999]
used = [k for p in pairs for k in p]
order = used + [k for k in range(N) if k not in used]
np.savez(sys.argv[2], X=Y[order], E=E)
print(f"N={N} E={E:.12f} antipodal pairs: {len(pairs)}; types: " + ",".join(str(c) for c in sum([[i, i] for i in range(len(pairs))], []) + [len(pairs)] * (N - len(used))))
