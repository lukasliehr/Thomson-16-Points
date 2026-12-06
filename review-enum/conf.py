"""Reviewer's script: point configurations for the tests (standard library only).

    python3 conf.py OUT.json [SEEDS=40]

Minimises the Thomson energy of 16 points on the unit sphere from random starts (projected gradient descent with
backtracking, then Newton-like polishing by plain descent to a gradient below 1e-12), keeps the distinct local minima
found, and along the descents keeps snapshots with max inner product <= 0.76 at several energy levels.
Written from the definition E = sum over pairs 1/|x_i - x_j|; nothing is read from the repository under review.
"""
import json
import math
import random
import sys

N = 16
ESTAR = 92.911655302544943


def energy(X):
    e = 0.0
    for i in range(N):
        xi = X[i]
        for j in range(i + 1, N):
            xj = X[j]
            d2 = (xi[0] - xj[0]) ** 2 + (xi[1] - xj[1]) ** 2 + (xi[2] - xj[2]) ** 2
            e += 1.0 / math.sqrt(d2)
    return e


def grad(X):
    """Tangential gradient of the energy."""
    G = [[0.0, 0.0, 0.0] for _ in range(N)]
    for i in range(N):
        xi = X[i]
        for j in range(i + 1, N):
            xj = X[j]
            dx, dy, dz = xi[0] - xj[0], xi[1] - xj[1], xi[2] - xj[2]
            d2 = dx * dx + dy * dy + dz * dz
            w = d2 ** -1.5
            G[i][0] -= w * dx
            G[i][1] -= w * dy
            G[i][2] -= w * dz
            G[j][0] += w * dx
            G[j][1] += w * dy
            G[j][2] += w * dz
    for i in range(N):
        x, g = X[i], G[i]
        r = g[0] * x[0] + g[1] * x[1] + g[2] * x[2]
        g[0] -= r * x[0]
        g[1] -= r * x[1]
        g[2] -= r * x[2]
    return G


def step(X, G, h):
    Y = []
    for x, g in zip(X, G):
        y = [x[0] - h * g[0], x[1] - h * g[1], x[2] - h * g[2]]
        r = math.sqrt(y[0] ** 2 + y[1] ** 2 + y[2] ** 2)
        Y.append([y[0] / r, y[1] / r, y[2] / r])
    return Y


def tmax(X):
    return max(X[i][0] * X[j][0] + X[i][1] * X[j][1] + X[i][2] * X[j][2] for i in range(N) for j in range(i + 1, N))


def rand_conf(rng):
    X = []
    for _ in range(N):
        while True:
            v = [rng.gauss(0, 1) for _ in range(3)]
            r = math.sqrt(sum(c * c for c in v))
            if r > 1e-6:
                X.append([c / r for c in v])
                break
    return X


def descend(X, snaps=None, levels=(), tol=1e-13, maxit=200000):
    e = energy(X)
    h = 0.01
    pending = sorted(levels, reverse=True)
    for it in range(maxit):
        G = grad(X)
        g2 = sum(c * c for g in G for c in g)
        if g2 < tol * tol:
            break
        while True:
            Y = step(X, G, h)
            e2 = energy(Y)
            if e2 <= e - 0.3 * h * g2:
                break
            h *= 0.5
            if h < 1e-14:
                return X, e, math.sqrt(g2)
        X, e = Y, e2
        h *= 1.3
        while pending and e - ESTAR < pending[0]:
            lv = pending.pop(0)
            if snaps is not None and tmax(X) <= 0.76:
                snaps.append(dict(kind=f"descent<{lv}", E=e, X=X))
    return X, e, math.sqrt(sum(c * c for g in grad(X) for c in g))


if __name__ == "__main__":
    out = sys.argv[1]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    minima, snaps = [], []
    for s in range(seeds):
        rng = random.Random(1000 + s)
        X, e, g = descend(rand_conf(rng), snaps, (1.0, 0.5, 0.3, 0.2, 0.1, 0.05, 0.03, 0.02, 0.01, 0.005, 0.002, 0.0005))
        known = [m for m in minima if abs(m["E"] - e) < 1e-9]
        if known:
            known[0]["hits"] += 1
        else:
            minima.append(dict(kind="minimum", E=e, grad=g, X=X, hits=1, tmax=tmax(X)))
        print(f"seed {s}: E - E* = {e - ESTAR:+.3e}  |grad| = {g:.1e}  tmax = {tmax(X):.4f}", flush=True)
    minima.sort(key=lambda m: m["E"])
    for m in minima:
        print(f"minimum E = {m['E']:.12f} (E - E* = {m['E'] - ESTAR:+.3e}), hits {m['hits']}, tmax {m['tmax']:.4f}")
    json.dump(dict(minima=minima, snaps=snaps), open(out, "w"))
    print(f"{len(minima)} minima, {len(snaps)} snapshots written to {out}")
