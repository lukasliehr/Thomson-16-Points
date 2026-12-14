"""Find a stationarity certificate using a sampled second-order cone program.

    python -B smaller/stationary/search_gap.py OUTPUT.json T

The solver is a discovery tool. Only the exact interval verifier establishes a result.
"""

import json
from math import factorial
import os
from pathlib import Path
import sys

for name in (
    "RAYON_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ[name] = "1"

import clarabel as cl
import numpy as np
from numpy.polynomial import Legendre
from numpy.polynomial.legendre import legvander
import scipy.sparse as sp

TARGET = 92.911655303
T = 0.1
TOP = 0.717
D = 11


def harmonic_features(x, y):
    """Normalized real spherical harmonics with even angular order."""
    u = (x + y) / (2 * np.sqrt(0.5 + 0.5 * T))
    v = (x - y) / (2 * np.sqrt(0.5 - 0.5 * T))
    columns = []
    sizes = []
    for l in range(1, D + 1):
        sizes.append(l // 2 + 1)
        for m in range(0, l + 1, 2):
            angle = sum(
                (-1) ** k
                * factorial(m)
                / factorial(2 * k)
                / factorial(m - 2 * k)
                * v ** (m - 2 * k)
                * (1 - u * u - v * v) ** k
                for k in range(m // 2 + 1)
            )
            gamma = np.sqrt((1 + (m > 0)) * factorial(l - m) / factorial(l + m))
            columns.append(gamma * Legendre.basis(l).deriv(m)(u) * angle)
    return np.array(columns).T, sizes


def solve(x, y):
    features, sizes = harmonic_features(x, y)
    # Variables are h, normalized harmonic weights, the square penalties,
    # a shared per-point lower bound, and the stationarity multiplier.
    H = np.arange(D + 1)
    A = np.arange(sum(sizes)) + D + 1
    R = np.arange(D) + D + 1 + len(A)
    B = 2 * D + 1 + len(A)
    I = np.eye(B + 2)
    obj = (
        -91 * I[H[0]]
        + 7.0 * I[H[1:]].sum(axis=0)
        + I[R].sum(axis=0)
        - 14 * I[B]
        - I[-1] * 2 * (1 - T * T) * (2 - 2 * T) ** -1.5
    )
    g = np.linspace(-1, TOP, 3001)
    deriv = (y - T * x) * (2 - 2 * x) ** -1.5 + (x - T * y) * (2 - 2 * y) ** -1.5
    rows = [
        legvander(g, D) @ I[H],
        I[B][None, :] - features @ I[A] - deriv[:, None] * I[-1],
    ]
    rhs = [1 / np.sqrt(2 - 2 * g), 1 / np.sqrt(2 - 2 * x) + 1 / np.sqrt(2 - 2 * y)]
    cones = [cl.NonnegativeConeT(sum(len(a) for a in rhs))]
    for i in range(D):
        u, v = I[R[i]], I[H[i + 1]]
        q = I[A[sum(sizes[:i]) : sum(sizes[: i + 1])]]
        rows.append(np.vstack([-(u + v), v - u, np.sqrt(2) * q]))
        rhs.append(np.zeros(2 + len(q)))
        cones.append(cl.SecondOrderConeT(2 + len(q)))
    settings = cl.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    solver = cl.DefaultSolver(
        sp.csc_matrix((len(obj), len(obj))),
        obj,
        sp.csc_matrix(np.vstack(rows)),
        np.concatenate(rhs),
        cones,
        settings,
    )
    result = solver.solve()
    z = np.array(result.x)
    print(
        result.status,
        "sampled margin",
        -result.obj_val - TARGET + 1 / np.sqrt(2 - 2 * T),
    )
    active = np.where(np.array(result.z)[len(g) : len(g) + len(x)] > 2e-6)[0]
    return z[H], z[A], z[-1], active


def generate():
    extra = []
    g = np.r_[np.linspace(-1, 0.3, 32), np.linspace(0.3, TOP, 12)[1:]]
    i, j = np.triu_indices(len(g))
    j = j[g[i] <= 0.3]
    i = i[g[i] <= 0.3]
    for step in range(5):
        x, y = g[i], g[j]
        if extra:
            x, y = np.hstack([np.array([x, y]), np.array(extra).T])
        h, w, c, active = solve(x, y)
        if step == 4:
            break
        for index in active:
            for a in [-1, 0, 1]:
                for b in [-1, 0, 1]:
                    p, q = (
                        x[index] + a * 0.017 / 3**step,
                        y[index] + b * 0.017 / 3**step,
                    )
                    if (a or b) and -1 <= p <= q <= TOP and p <= 0.3:
                        extra.append([p, q])

    h[h < 1e-8] = 0
    g = np.linspace(-1, TOP, 100001)
    h[0] -= max(0, (legvander(g, D) @ h - 1 / np.sqrt(2 - 2 * g)).max() + 1e-7)
    p, q = (1 + T) / 2, (1 - T) / 2
    k = 0
    weights = {}
    for l in range(1, D + 1):
        for m in range(0, l + 1, 2):
            if h[l] > 0:
                gamma = np.sqrt((1 + (m > 0)) * factorial(l - m) / factorial(l + m))
                val = w[k] * gamma / (p ** (0.5 * l) * q ** (0.5 * m))
                weights[f"{l},{m}"] = round(float(val), 18)
            k += 1
    return dict(t=T, h=[round(float(v), 13) for v in h], c=round(float(c), 13), ws=weights)


if __name__ == "__main__":
    T = float(sys.argv[2])
    Path(sys.argv[1]).write_text(json.dumps(generate(), indent=1))
