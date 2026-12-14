"""Exploratory search for wider gap witnesses. Outside the proof."""

import os
import math
import json
import sys

for var in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[var] = "1"
from generate_pair import BASE, Q

sys.path.insert(0, str(BASE / "Certificates/Reference/smaller/stationary"))
import search_gap as g
import clarabel as cl
import numpy as np
from numpy.polynomial.legendre import legvander
import scipy.sparse as sp


def solve(lo, hi, n=30, steps=4, degree=11):
    D = degree
    g.D = degree
    ts = np.linspace(lo, hi, 3)
    T = float((lo + hi) / 2)
    p, q = (1 + T) / 2, (1 - T) / 2
    hgrid = np.linspace(-1, 0.8, 3601)
    orders = [(l, m) for l in range(1, D + 1) for m in range(0, l + 1, 2)]
    sizes = [l // 2 + 1 for l in range(1, D + 1)]
    nv = D + 1 + len(orders) + D * len(ts) + 2
    I = np.eye(nv)
    H = I[: D + 1]
    A = I[D + 1 : D + 1 + len(orders)]
    R = I[D + 1 + len(orders) : -2].reshape(len(ts), D, nv)
    Z, C = I[-2:]
    X = np.r_[np.linspace(-1, 0.3, n), np.linspace(0.3, 0.717, n // 3)[1:]]
    i, j = np.triu_indices(len(X))
    u = X[i]
    v = X[j]
    mask = u <= 0.3
    u, v = u[mask], v[mask]
    grids = [(u.copy(), v.copy()) for _ in ts]
    settings = cl.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    for step in range(steps):
        rows = [legvander(hgrid, D) @ H, -C[None, :]]
        rhs = [1 / np.sqrt(2 - 2 * hgrid), np.array([0.4999])]
        extra = []
        cone = []
        for ti, t in enumerate(ts):
            x, y = grids[ti]
            g.T = t
            features, _ = g.harmonic_features(x, y)
            scales = np.array(
                [
                    ((1 + t) / (1 + T)) ** (0.5 * l) * ((1 - t) / (1 - T)) ** (0.5 * m)
                    for l, m in orders
                ]
            )
            f = 1 / np.sqrt(2 - 2 * t)
            deriv = (y - t * x) * (2 - 2 * x) ** (-1.5) + (x - t * y) * (2 - 2 * y) ** (
                -1.5
            )
            rows.append(
                Z[None, :]
                - 91 * H[0]
                + 7 * H[1:].sum(axis=0)
                + R[ti].sum(axis=0)
                - 14 * features @ (scales[:, None] * A)
                - C[None, :] * ((1 + t) * f + 14 * deriv[:, None])
            )
            rhs.append(
                f + 14 * (1 / np.sqrt(2 - 2 * x) + 1 / np.sqrt(2 - 2 * y)) - g.TARGET
            )
            a = 0
            for l, d in enumerate(sizes):
                r, h = R[ti, l], H[l + 1]
                k = A[a : a + d] * scales[a : a + d, None]
                extra.append(np.vstack([-(r + h), h - r, np.sqrt(2) * k]))
                cone.append(cl.SecondOrderConeT(d + 2))
                a += d
        cones = [cl.NonnegativeConeT(sum(len(a) for a in rhs))] + cone
        solver = cl.DefaultSolver(
            sp.csc_matrix((nv, nv)),
            -Z,
            sp.csc_matrix(np.vstack(rows + extra)),
            np.r_[np.concatenate(rhs), np.zeros(sum(len(q) for q in extra))],
            cones,
            settings,
        )
        sol = solver.solve()
        z = np.array(sol.x)
        if z[-2] < -0.00005:
            break
        if step + 1 >= steps:
            break
        off = len(hgrid) + 1
        for m, (x, y) in enumerate(grids):
            act = np.flatnonzero(np.array(sol.z[off : off + len(x)]) > 1e-5)
            off += len(x)
            new = []
            for ix in act:
                for di in [-1, 0, 1]:
                    for dj in [-1, 0, 1]:
                        a, b = (
                            x[ix] + di * 0.022 / 3**step,
                            y[ix] + dj * 0.022 / 3**step,
                        )
                        if (di or dj) and -1 <= a <= b <= 0.717 and a <= 0.3:
                            new.append((a, b))
            if new:
                a, b = np.array(new).T
                grids[m] = (np.r_[x, a], np.r_[y, b])
    h = (H @ z).copy()
    h[h < 1.0e-8] = 0
    dense = np.linspace(-1, 0.8, 100001)
    h[0] -= max(
        0, (legvander(dense, D) @ h - 1 / np.sqrt(2 - 2 * dense)).max() + 1.0e-7
    )
    weights = {}
    for (l, m), a in zip(orders, A @ z):
        if h[l] > 0:
            gamma = np.sqrt(
                (1 + (m > 0)) * math.factorial(l - m) / math.factorial(l + m)
            )
            weights[f"{l},{m}"] = round(
                float(a * gamma / p ** (0.5 * l) / q ** (0.5 * m)), 18
            )
    return z[-2], json.loads(
        json.dumps(
            dict(
                t=T,
                h=[round(float(v), 13) for v in h],
                c=round(float(z[-1]), 13),
                ws=weights,
            )
        ),
        parse_float=Q,
    )
