"""Cells of graphs on 16 vertices for the top of the proof at a contact threshold theta: configuration files for
tbsym.py (cells with a symmetry) and runcell.py (cells without).  Floating point experiments; nothing is a certificate.

    python gcell.py SAMP.json OUTDIR SELECT MODE [MODE ...] [D=6] [zonal=12]          (run it from src/)

SAMP.json: a sample of samp30.py (graphs with the minimiser of their cell).  SELECT: `all`, a rank or a range of ranks
`a-b` in the order of the least energy (0 is the candidate's graph), or `aut>=K` (graphs with at least K automorphisms).
MODE, one file each, named g<rank>-<mode>.json:
  whole        the cell that the enumeration tests at level 16: edges in [theta, top], other pairs in [-1, theta]
  high:S       edges in [S, top], other pairs in [-1, theta]            (every edge "really in contact")
  own:M        every edge in the half [theta, M] or [M, top] that holds its value in the minimiser of the cell
  box:R        every pair within R of its value in the minimiser of the cell, inside its interval of the whole cell
  lowe:S:I     the I-th edge orbit of the graph (orbits of its automorphism group, sorted) in [theta, S], the other
               edges in [theta, top]                                     (one orbit "in the twilight", the rest untyped)
  lowh:S:I     the same with the other edges in [S, top]                (one orbit in the twilight, the rest high)
  lowv:S:I, lowvh:S:I   the same two with the I-th class of edges by their value in the minimiser (lowest value first)
  hiv:S:I      the I-th class of edges by value in [S, top], the other edges in [theta, top]   (one class typed high)
  hixv:S:I     the I-th class of edges by value in [theta, top], the other edges in [S, top]   (one class untyped)
The files hold meta data: key of the graph, least energy of the whole cell (eps), number of automorphisms.
"""
import json
import os
import sys
from fractions import Fraction as F

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):       # before numpy: one thread, or the
    os.environ.setdefault(_v, "1")                                             # linear algebra spins on every core
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import numpy as np  # noqa: E402

import enum16 as e  # noqa: E402
import geo16 as g  # noqa: E402

N = 16
TOP = "19/25"
ESTAR = 92.911655302544943


def fr(x):
    """A short exact fraction for a float (4 decimals)."""
    return str(F(round(float(x) * 10000), 10000))


def adjacency(key):
    n, adj, _ = e.pat_of_key(key)
    A = np.zeros((N, N), bool)
    for i in range(N):
        for j in e.bits(adj[i]):
            A[i, j] = True
    return A


def edge_orbits(A, auts):
    seen, orbs = set(), []
    for i in range(N):
        for j in range(i + 1, N):
            if A[i, j] and (i, j) not in seen:
                o = sorted({tuple(sorted((p[i], p[j]))) for p in auts})
                seen.update(o)
                orbs.append(o)
    return orbs


def make(key, r, rank, mode, theta, D, zonal):
    A = adjacency(key)
    X = np.array(r["X"])
    G = X @ X.T
    th = str(theta)
    pb = {}
    parts = mode.split(":")
    orbs = None
    cat = None
    if parts[0] in ("q", "hs"):
        # q:S:NSOFT:I:stiff   the caterpillar over the NSOFT softest edge orbits (order of twil.py, file
        #                     rec/twil-g<rank>.json): the soft orbits before position I in [S, top], the representative of
        #                     orbit I in [theta, S], the rest of the soft orbits untyped; stiff orbits: `u` untyped, `h` in [S, top]
        # hs:S:NSOFT:stiff    the NSOFT softest orbits in [S, top]; stiff orbits `u` untyped or `h` in [S, top]
        tw = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rec", f"twil-g{rank:03d}.json")))
        assert tw["key"] == key
        order = tw["order"]
        ns = int(parts[2])
        soft = order[len(order) - ns:]
        stiff = order[:len(order) - ns]
        cat = {}
        how = parts[4] if parts[0] == "q" else parts[3]
        for o in stiff:
            for i, j in o["orbit"]:
                cat[(i, j)] = "high" if how == "h" else "any"
        if parts[0] == "hs":
            for o in soft:
                for i, j in o["orbit"]:
                    cat[(i, j)] = "high"
        else:
            I = int(parts[3])
            if I >= len(soft):
                return None
            for k, o in enumerate(soft):
                for i, j in o["orbit"]:
                    cat[(i, j)] = "high" if k < I else "any"
            cat[tuple(soft[I]["rep"])] = "low"
    if parts[0] in ("lowe", "lowh", "lowv", "lowvh", "hiv", "hixv"):
        if parts[0] in ("lowe", "lowh"):
            orbs = edge_orbits(A, g.automorphisms(A))
        else:                                   # classes of edges by their value in the minimiser, lowest first
            cl = {}
            for i in range(N):
                for j in range(i + 1, N):
                    if A[i, j]:
                        cl.setdefault(round(float(G[i, j]), 4), []).append((i, j))
            orbs = [cl[v] for v in sorted(cl)]
        I = int(parts[2])
        if I >= len(orbs):
            return None
        low = set(orbs[I])
    for i in range(N):
        for j in range(i + 1, N):
            lo, hi = (th, TOP) if A[i, j] else ("-1", th)
            if parts[0] == "high" and A[i, j]:
                lo = parts[1]
            elif parts[0] == "own" and A[i, j]:
                if G[i, j] >= float(F(parts[1])):
                    lo = parts[1]
                else:
                    hi = parts[1]
            elif parts[0] == "box":
                R = float(F(parts[1]))
                lo = fr(max(float(F(lo)), G[i, j] - R))
                hi = fr(min(float(F(hi)), G[i, j] + R))
            elif parts[0] in ("lowe", "lowh", "lowv", "lowvh") and A[i, j]:
                if (i, j) in low:
                    hi = parts[1]
                elif parts[0] in ("lowh", "lowvh"):
                    lo = parts[1]
            elif cat is not None and A[i, j]:
                c = cat[(i, j)]
                if c == "high":
                    lo = parts[1]
                elif c == "low":
                    hi = parts[1]
            elif parts[0] == "hiv" and A[i, j]:
                if (i, j) in low:
                    lo = parts[1]
            elif parts[0] == "hixv" and A[i, j]:
                if (i, j) not in low:
                    lo = parts[1]
            pb[f"{i},{j}"] = [lo, hi]
    name = f"g{rank:03d}-{mode.replace(':', '_').replace('/', '_')}"
    meta = dict(key=key, eps=r["eps"], theta=th, top=TOP, mode=mode, rank=rank, Estar=ESTAR)
    if orbs is not None:
        meta["orbit_size"] = len(orbs[int(parts[2])])
        meta["orbit_value"] = float(np.mean([G[i, j] for i, j in orbs[int(parts[2])]]))
    return name, dict(N=N, name=name, D=D, class_sizes=[1] * N, pair_bounds=pb, box_products=False, reference=ESTAR,
                      zonal=zonal, minor_deg=max(zonal, D), meta=meta)


if __name__ == "__main__":
    samp, outdir, select = sys.argv[1:4]
    modes = [a for a in sys.argv[4:] if "=" not in a]
    kw = dict(a.split("=") for a in sys.argv[4:] if "=" in a)
    D, zonal = int(kw.get("D", 6)), int(kw.get("zonal", 12))
    d = json.load(open(samp))
    theta = F(d["theta"]).limit_denominator(1000)
    rows = sorted(((r["eps"], k) for k, r in d["graphs"].items() if r["eps"] is not None))
    sel = []
    for rank, (eps, k) in enumerate(rows):
        if select == "all":
            ok = True
        elif select.startswith("aut>="):
            ok = len(g.automorphisms(adjacency(k))) >= int(select[5:])
        elif "-" in select:
            a, b = map(int, select.split("-"))
            ok = a <= rank <= b
        else:
            ok = rank == int(select)
        if ok:
            sel.append((rank, k))
    os.makedirs(outdir, exist_ok=True)
    for rank, k in sel:
        for mode in modes:
            res = make(k, d["graphs"][k], rank, mode, theta, D, zonal)
            if res is None:
                continue
            name, cfg = res
            json.dump(cfg, open(os.path.join(outdir, name + ".json"), "w"))
            print(name, f"eps {d['graphs'][k]['eps']:.4f}", cfg["meta"].get("orbit_size", ""), f"{cfg['meta'].get('orbit_value', 0):.4f}" if "orbit_value" in cfg["meta"] else "")
