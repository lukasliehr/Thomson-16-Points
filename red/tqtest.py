"""Tests and single solves of the sampled three-point bound of high degree on typed cells (tq.py).  Floating point.

    python tqtest.py untyped K L [TMAX=0.76]                      one class of 16 points (compare with tp.py)
    python tqtest.py star THETA KLAB K L DH GROUPS [ROUNDS]       cell of the first KLAB points of a breadth-first order of X*
    python tqtest.py key THETA KEY K L DH GROUPS [ROUNDS]         cell of a pattern of the enumeration
GROUPS: typed (one kernel per class), blind (one kernel), lf (one for the labelled points, one for the free ones).
"""
import json
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
import tq  # noqa: E402


def load_star():
    for up in ("..", os.path.join("..", "..")):
        p = os.path.join(HERE, up, "runs", "cand_d3_s1_N16.npz")
        if os.path.exists(p):
            z = np.load(p)
            return z["Y"], float(z["E"])
    raise SystemExit("runs/cand_d3_s1_N16.npz not found")


def bfs_order(G, theta, root):
    n = len(G)
    order, seen = [root], {root}
    i = 0
    while len(order) < n:
        if i < len(order):
            v = order[i]
            i += 1
            for u in sorted(range(n), key=lambda q: -G[v, q]):
                if u not in seen and G[v, u] >= theta:
                    order.append(u)
                    seen.add(u)
        else:
            u = min(set(range(n)) - seen)
            order.append(u)
            seen.add(u)
    return order


def cell_from_config(Y, order, k, theta, top=0.76):
    G = Y @ Y.T
    n = len(Y)
    lab, free = order[:k], order[k:]
    iv = {}
    for i in range(k):
        for j in range(i + 1, k):
            iv[(i, j)] = (theta, top) if G[lab[i], lab[j]] >= theta else (-1.0, theta)
    if free:
        for i in range(k):
            closed = all(G[lab[i], x] < theta for x in free)
            iv[(i, k)] = (-1.0, theta if closed else top)
        if len(free) >= 2:
            iv[(k, k)] = (-1.0, top)
    sizes = [1] * k + ([len(free)] if free else [])
    cls = [0] * n
    for i, a in enumerate(order):
        cls[a] = i if i < k else k
    return sizes, iv, cls


def groups_of(mode, sizes):
    nc = len(sizes)
    if mode == "typed":
        return list(range(nc))
    if mode == "blind":
        return [0] * nc
    if mode == "lf":
        return [0 if s == 1 else 1 for s in sizes] if any(s > 1 for s in sizes) else [0] * nc
    raise SystemExit("GROUPS: typed, blind or lf")


def show(rec):
    print("  ", json.dumps(rec), flush=True)


# options of the cutting planes, as NAME=VALUE anywhere on the command line: ng, ngw (starting grid: ng + ngw * length
# nodes per interval), nrand (random points per triple type and round), maxadd (new conditions per type and round)
OPT = dict(ng=4, ngw=4.0, nrand=3000, maxadd=150, threads=1)
for _a in [a for a in sys.argv if "=" in a]:
    _k, _v = _a.split("=")
    OPT[_k] = float(_v) if _k == "ngw" else int(_v)
    sys.argv.remove(_a)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "untyped":
        K, L = int(sys.argv[2]), int(sys.argv[3])
        tmax = float(sys.argv[4]) if len(sys.argv) > 4 else 0.76
        m = tq.TQ([16], {(0, 0): (-1.0, tmax)}, K=K, L=L, dh=0)
        r = m.run(rounds=10, ng=max(14, K + 8), ngw=0.0, nrand=200000, maxadd=3000, log=show)
        print(f"RESULT untyped K={K} L={L} tmax={tmax}: bound - E* = {r['b']:.6f}, corrected {r['safe']:.6f}, {r['secs']} s", flush=True)
    elif cmd in ("star", "key"):
        theta = float(Fraction(sys.argv[2]))
        K, L, dh, gm = int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
        rounds = int(sys.argv[8]) if len(sys.argv) > 8 else 6
        Y, E = load_star()
        if cmd == "star":
            k = int(sys.argv[3])
            G = Y @ Y.T
            deg = (G >= theta).sum(axis=1) - 1
            order = bfs_order(G, theta, int(np.argmin(deg)))
            sizes, iv, cls = cell_from_config(Y, order, k, theta)
        else:
            sizes, iv = tq.cell_of_key(sys.argv[3], theta)
            cls = None
        m = tq.TQ(sizes, iv, K=K, L=L, dh=dh, groups=groups_of(gm, sizes))
        print(f"cell: sizes {sizes}, {len(m.T)} triple types, {len(m.P)} pair types, {m.nvar} unknowns", flush=True)
        t0 = time.time()
        r = m.run(rounds=rounds, log=show, **OPT)
        print(f"RESULT {cmd} {sys.argv[3]} theta={sys.argv[2]} K={K} L={L} dh={dh} groups={gm}: bound - E* = {r['b']:.6f}, corrected {r['safe']:.6f}, "
              f"status {r['status']}, {r['rounds']} rounds, {time.time() - t0:.0f} s", flush=True)
        if cls is not None and r["status"] != "EmptyType":
            for name, Z in (("X*", Y), ("random", None)):
                if Z is None:
                    rng = np.random.default_rng(1)
                    Z = rng.normal(size=(16, 3))
                    Z /= np.linalg.norm(Z, axis=1, keepdims=True)
                Ec, bound, ssum, ksum, zsum = m.check_identity(m.x, Z, cls)
                print(f"identity on {name}: E = {Ec:.9f}; bound + slacks + kernel sum + zonal sum = {bound + ssum + ksum + zsum:.9f} "
                      f"(bound {bound - E:+.6f} + E*, slacks {ssum:.6f}, kernels {ksum:.6f}, zonal {zsum:.6f})", flush=True)
    else:
        raise SystemExit(__doc__)
