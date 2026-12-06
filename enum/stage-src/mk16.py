"""Configurations of labelled cells for 16 points on S^2 in the format of tb2.py / tbx.py (typed three-point bound with
exact identities on product cells).  Floating point search layer; nothing here is a proof.

usage: mk16.py OUTDIR KIND [options]

KIND
  box    --centre star|saddle|x2 --delta d [--pen c]      every point a class, all inner products within d of the centre;
                                                           --pen c: bound for sum f(t) - c sum (t - t0)^2 (penalized energy)
  graph  --k K [--sat] [--order bfs|file] [--centre ...]   the first K points (in the order) labelled with the contact graph
                                                           they have in the centre configuration (edges [theta, top], other
                                                           pairs [-1, theta]); the other 16 - K points one class with
                                                           [-1, top] to everything; with --sat the rest class has [-1, theta]
                                                           to every labelled point all of whose neighbours are labelled
common: --theta 0.40 --top 0.76 --D 6 --name NAME
"""
import sys, os, json, argparse
from fractions import Fraction as F
from math import floor, ceil
import numpy as np
import geo16 as g

DEN = 10000


def frac(x):
    return str(F(int(round(x * DEN)), DEN))


def interval(lo, hi, top):
    lo = max(floor(lo * DEN + 1e-9) / DEN, -1.0)
    hi = min(ceil(hi * DEN - 1e-9) / DEN, top)
    return [frac(lo), frac(hi)]


def centres():
    X, X2 = g.load_candidate()
    S = np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3)
    return dict(star=g.relax(X), x2=g.relax(X2), saddle=g.normalize(S))


def bfs_order(A, root):
    """Breadth-first order from root; the neighbours of a vertex are appended in cyclic order where possible."""
    n = len(A)
    order, seen = [root], {root}
    q = 0
    while q < len(order):
        v = order[q]
        q += 1
        nb = [w for w in range(n) if A[v, w] and w not in seen]
        # greedy chain: start with the neighbour adjacent to the most recently placed vertices
        while nb:
            nb.sort(key=lambda w: (-sum(A[w, u] for u in order[-3:]), w))
            w = nb.pop(0)
            order.append(w)
            seen.add(w)
    for v in range(n):
        if v not in seen:
            order.append(v)
    return order


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("kind")
    ap.add_argument("--centre", default="star")
    ap.add_argument("--delta", type=float, default=0.08)
    ap.add_argument("--pen", type=float, default=0.0)
    ap.add_argument("--k", type=int, default=16)
    ap.add_argument("--sat", action="store_true")
    ap.add_argument("--order", default="bfs")
    ap.add_argument("--root", type=int, default=-1)
    ap.add_argument("--theta", type=float, default=0.40)
    ap.add_argument("--theta2", type=float, default=None, help="second threshold: three states [-1,theta], [theta,theta2], [theta2,top]")
    ap.add_argument("--top", type=float, default=0.76)
    ap.add_argument("--D", type=int, default=6)
    ap.add_argument("--name", default=None)
    ap.add_argument("--zonal", type=int, default=0, help="two-point terms up to this degree (tby.py / tbsym.py)")
    ap.add_argument("--outer", type=float, default=0.12)
    ap.add_argument("--pairval", type=float, default=0.0019)
    ap.add_argument("--side", type=int, default=1)
    ap.add_argument("--cell", action="store_true", help="kind slab: intersect all intervals with the contact cell of the centre")
    ap.add_argument("--free", default="", help="kind partial: indices of the free points (file order)")
    ap.add_argument("--fcap", type=float, default=None, help="no rooted features for pairs whose inner product in the centre is below this value")
    ap.add_argument("--fcapdeg", type=int, default=-1, help="largest feature degree of the capped pairs (-1: none)")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    C = centres()
    if a.centre.startswith("stat:"):
        # configuration number INDEX of the list of stationary points of the earlier attack (read only)
        C[a.centre] = g.normalize(np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[int(a.centre[5:])])
    if a.centre.startswith("file:"):
        # file:PATH:INDEX  configuration number INDEX of an npy file of shape (n, 16, 3)
        _, pth, idx = a.centre.split(":")
        C[a.centre] = g.normalize(np.load(pth).reshape(-1, 16, 3)[int(idx)])
    X = C[a.centre]
    Estar = g.energy(C["star"])
    G = X @ X.T
    A = G >= a.theta
    np.fill_diagonal(A, False)
    N = 16
    if a.kind == "box":
        pb = {f"{i},{j}": interval(G[i, j] - a.delta, G[i, j] + a.delta, a.top) for i in range(N) for j in range(i + 1, N)}
        name = a.name or f"box-{a.centre}-d{int(round(1000 * a.delta)):03d}-D{a.D}" + (f"-c{int(round(1e4 * a.pen)):04d}" if a.pen else "")
        cfg = dict(N=N, name=name, D=a.D, class_sizes=[1] * N, pair_bounds=pb, box_products=False, reference=Estar,
                   meta=dict(Estar=Estar, delta=a.delta, centre=a.centre, pen=a.pen, order=list(range(N))))
        if a.fcap is not None:
            cfg["feature_cap"] = {f"{i},{j}": a.fcapdeg for i in range(N) for j in range(i + 1, N) if G[i, j] < a.fcap}
            cfg["name"] = name = name + f"-f{int(round(100 * a.fcap)):+04d}" + (f"d{a.fcapdeg}" if a.fcapdeg >= 0 else "")
            cfg["meta"]["fcap"] = a.fcap
        if a.pen:
            # pair_extra: polynomial added to the potential, monomial coefficients in t:  -c (t - t0)^2
            cfg["pair_extra"] = {f"{i},{j}": [-a.pen * G[i, j] ** 2, 2 * a.pen * G[i, j], -a.pen] for i in range(N) for j in range(i + 1, N)}
    elif a.kind == "graph":
        deg = A.sum(1)
        root = a.root if a.root >= 0 else int(np.argmax(deg))
        order = bfs_order(A, root) if a.order == "bfs" else list(range(N))
        k = a.k
        lab = order[:k]
        sizes = [1] * k + ([N - k] if k < N else [])
        pb = {}
        for p in range(k):
            for q in range(p + 1, k):
                i, j = lab[p], lab[q]
                if a.theta2 is not None and A[i, j]:
                    pb[f"{p},{q}"] = [frac(a.theta2), frac(a.top)] if G[i, j] >= a.theta2 else [frac(a.theta), frac(a.theta2)]
                else:
                    pb[f"{p},{q}"] = [frac(a.theta), frac(a.top)] if A[i, j] else [frac(-1), frac(a.theta)]
        nsat = 0
        if k < N:
            for p in range(k):
                i = lab[p]
                sat = a.sat and all((not A[i, w]) or (w in lab) for w in range(N))
                nsat += sat
                pb[f"{p},{k}"] = [frac(-1), frac(a.theta if sat else a.top)]
            if N - k >= 2:
                pb[f"{k},{k}"] = [frac(-1), frac(a.top)]
        name = a.name or f"graph-{a.centre.replace(':', '').replace('/', '').replace('.', '')}-k{k:02d}-{a.order}{'-sat' if a.sat else ''}-D{a.D}"
        cfg = dict(N=N, name=name, D=a.D, class_sizes=sizes, pair_bounds=pb, box_products=False, reference=Estar,
                   meta=dict(Estar=Estar, theta=a.theta, top=a.top, labelled=k, order=order, saturated=nsat, centre=a.centre))
    elif a.kind == "slab":
        # shell between the boxes of half-widths delta and outer around the centre: the pair (i, j) (first pair whose inner
        # product in the centre is --pairval) lies beyond delta on the given side, all pairs within outer.  --inner K: the
        # first K pairs of the peeling order (pairs sorted by decreasing inner product of the centre) are confined to the
        # inner box, as in a peeling cover; default 0 = the widest slab of its pair.
        cand = [(i, j) for i in range(N) for j in range(i + 1, N) if abs(G[i, j] - a.pairval) < 2e-4]
        i0, j0 = cand[0]
        pb = {f"{i},{j}": interval(G[i, j] - a.outer, G[i, j] + a.outer, a.top) for i in range(N) for j in range(i + 1, N)}
        pb[f"{i0},{j0}"] = interval(G[i0, j0] + a.delta, G[i0, j0] + a.outer, a.top) if a.side > 0 else interval(G[i0, j0] - a.outer, G[i0, j0] - a.delta, a.top)
        if a.cell:
            # intersect with the contact cell of the centre: edges [theta, top], other pairs [-1, theta]
            for i in range(N):
                for j in range(i + 1, N):
                    l, h = (float(F(x)) for x in pb[f"{i},{j}"])
                    cl, ch = (a.theta, a.top) if A[i, j] else (-1.0, a.theta)
                    assert max(l, cl) < min(h, ch), "empty interval"
                    pb[f"{i},{j}"] = [frac(max(l, cl)), frac(min(h, ch))]
        name = a.name or f"slab-{a.centre}-p{int(round(1000 * a.pairval)):+05d}{'p' if a.side > 0 else 'm'}-d{int(round(1000 * a.delta)):03d}-o{int(round(1000 * a.outer)):03d}{'-cell' if a.cell else ''}"
        cfg = dict(N=N, name=name, D=a.D, class_sizes=[1] * N, pair_bounds=pb, box_products=False, reference=Estar,
                   meta=dict(Estar=Estar, delta=a.delta, outer=a.outer, pair=[i0, j0], side=a.side, centre=a.centre))
    elif a.kind == "partial":
        # all 16 points classes of their own; the points of --free have [-1, top] to everything, the other pairs their
        # state in the centre configuration (two or three states).  Same set of configurations as the cell with one class
        # of free points, and the same bound (tby.py, variance blocks), but the cell keeps the symmetries of the centre
        # that preserve the set of free points, so that tbsym.py applies.
        free = sorted(int(x) for x in a.free.split(",")) if a.free else []
        pb = {}
        for i in range(N):
            for j in range(i + 1, N):
                if i in free or j in free:
                    pb[f"{i},{j}"] = [frac(-1), frac(a.top)]
                elif a.theta2 is not None and A[i, j]:
                    pb[f"{i},{j}"] = [frac(a.theta2), frac(a.top)] if G[i, j] >= a.theta2 else [frac(a.theta), frac(a.theta2)]
                else:
                    pb[f"{i},{j}"] = [frac(a.theta), frac(a.top)] if A[i, j] else [frac(-1), frac(a.theta)]
        name = a.name or f"partial-{a.centre}-free{len(free):02d}"
        cfg = dict(N=N, name=name, D=a.D, class_sizes=[1] * N, pair_bounds=pb, box_products=False, reference=Estar,
                   meta=dict(Estar=Estar, theta=a.theta, theta2=a.theta2, top=a.top, free=free, centre=a.centre))
    else:
        raise SystemExit("unknown kind")
    if a.zonal:
        cfg["zonal"] = a.zonal
        cfg["minor_deg"] = max(a.zonal, a.D)
        if a.name is None:
            cfg["name"] += f"-z{a.zonal}"
    json.dump(cfg, open(os.path.join(a.out, cfg["name"] + ".json"), "w"), indent=1)
    print(cfg["name"], "classes", len(cfg["class_sizes"]), "sizes", cfg["class_sizes"][-1], cfg["meta"].get("saturated", ""))


if __name__ == "__main__":
    main()
