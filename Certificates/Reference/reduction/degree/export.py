"""Turn a sampled floating solution into rational data for check.py. Outside proof."""

import sys
import json
from pathlib import Path
import numpy as np
from math import sqrt

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "red"), str(ROOT / "src")]
import tq2

d, K, L = map(int, sys.argv[1:4])
if d == 0:
    d = "pair"
    m = tq2.TQ([2, 14], {(0, 0): (0.76, 0.80), (0, 1): (-1, 0.8), (1, 1): (-1, 0.8)}, Kg=[L, K], dh=8, L=12)
else:
    m = tq2.TQ(
        [1, d, 15 - d],
        {(0, 1): (0.3, 0.76), (0, 2): (-1, 0.3), (1, 1): (-1, 0.76), (1, 2): (-1, 0.76), (2, 2): (-1, 0.76)},
        Kg=[L, K],
        groups=[0, 1, 1],
        dh=8,
        L=12,
    )
x = np.load(sys.argv[4])
e = 48
scale = 2**e


def factor(index, n, zonal=False):
    a = np.zeros((n, n))
    i, j = m._iu[n]
    y = x[index : index + len(i)].copy()
    y[i != j] /= sqrt(2)
    a[i, j] = a[j, i] = y
    w, v = np.linalg.eigh(a)
    F = v * np.sqrt(np.maximum(0, w))
    if zonal:
        F /= np.sqrt(m.sizes)[:, None]
    return np.rint(F * scale).astype(int).tolist()


def key(t):
    return "".join(map(str, t))


roots = [[factor(m.iF[g, j], k + 1 - j) for j in range(k + 1)] for g, k in enumerate(m.Kg)]
Z = [factor(m.iZ[l], len(m.sizes), True) for l in range(1, 13)]
h = {
    key(p): {
        key(t): [round(float(z) * scale) for z in x[m.ih[p, t] : m.ih[p, t] + 8]]
        for t in m.W[p]
        if t != m.res[p]
    }
    for p in m.P
}
c = {key(t): round(float(x[m.ic[t]]) * scale) for t in m.T}
out = dict(degree=d, scale=e, roots=roots, zonal=Z, h=h, c=c)
Path(sys.argv[5]).write_text(json.dumps(out, separators=(",", ":")) + "\n")
print("sampled offset", m.objective() @ x - tq2.ESTAR)
