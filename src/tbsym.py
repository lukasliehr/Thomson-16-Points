"""Typed three-point bound on a labelled cell that is invariant under a group of relabellings: the program of tb2.py /
tbx.py restricted to invariant multipliers.  Floating point search layer: the result is a number, not a proof.

    python tbsym.py CONFIG.json [--over KEY=JSON] [--tol 1e-9] [--nosym] > record.json

The cell (every point a class of its own) is given as for tbx.py.  The group is the set of ALL permutations p of the labels
with  bounds(p a, p b) = bounds(a, b)  (and the same polynomial added to the potential, key "pair_extra"); it is found by
backtracking.  The conic program of tb2.py is
        minimize rhs.y   subject to   BF^T y = c_free,   BP^T y - c_psd in the product of the PSD cones,
y = multipliers (pseudo-moments) of the coefficient equations.  A relabelling p permutes the equations (the identity of the
triple {a,b,c} becomes that of {pa,pb,pc} with the variables permuted accordingly) and the PSD blocks.  The program is
convex and invariant, so its value does not change if y is restricted to invariant vectors, y = R yhat with one unknown per
orbit of equations.  Then the PSD conditions of the blocks of one orbit are copies of each other and one representative is
kept; the conditions BF^T R yhat = c_free are reduced to a maximal independent subset (they are copies of each other up to
the gauge of the share constants, which tb2.py fixes in a way that is not invariant).
For T (order 12) acting on the 16 points: 50 orbits of triples instead of 560.

The record holds the value of the reduced program (primal and dual objective of the solver).  The Gram matrices of the full
certificate are the transported matrices of the representatives divided by the orbit size; they are not expanded here.
"""
import argparse
import itertools
import json
import resource
import sys
import time

import numpy as np
import scipy.sparse as sp
import scipy.linalg as sla

import tbx
import tby


def automorphisms(cfg, limit=5000):
    """All permutations of the classes that preserve the class sizes, the intervals and the added pair polynomials."""
    sizes = cfg["class_sizes"]
    C = len(sizes)
    key = {}
    ex = cfg.get("pair_extra", {})
    for k, v in cfg["pair_bounds"].items():
        a, b = sorted(map(int, k.split(",")))
        e = ex.get(f"{a},{b}", ex.get(k))
        key[(a, b)] = (tuple(v), None if e is None else tuple(round(float(c), 12) for c in e))
    kf = lambda a, b: key[(a, b) if a <= b else (b, a)]
    sig = [(sizes[a], tuple(sorted(str(kf(a, b)) for b in range(C) if b != a))) for a in range(C)]
    out, p, used = [], [-1] * C, [False] * C

    def rec(a):
        if len(out) >= limit:
            return
        if a == C:
            out.append(tuple(p))
            return
        for c in range(C):
            if used[c] or sig[c] != sig[a]:
                continue
            if all(kf(a, b) == kf(c, p[b]) for b in range(a)):
                p[a] = c
                used[c] = True
                rec(a + 1)
                used[c] = False
                p[a] = -1
    rec(0)
    return out


def row_perm(m, p):
    """The permutation of the equations induced by the relabelling p (all classes of size one)."""
    perm = -np.ones(m.neq, dtype=np.int64)
    var = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
    E = np.array(m.exps)
    for tr in m.triples:
        img = [p[q] for q in tr]
        order = sorted(range(3), key=lambda q: img[q])
        tr2 = tuple(img[q] for q in order)
        pos = [order.index(q) for q in range(3)]
        vmap = [var[tuple(sorted((pos[i], pos[j])))] for (i, j) in ((0, 1), (0, 2), (1, 2))]
        off1 = m.eq_by["T_" + "_".join(map(str, tr))]["off"]
        off2 = m.eq_by["T_" + "_".join(map(str, tr2))]["off"]
        E2 = np.zeros_like(E)
        for old in range(3):
            E2[:, vmap[old]] = E[:, old]
        perm[off1 + np.arange(len(E))] = off2 + m.rowid[E2[:, 0], E2[:, 1], E2[:, 2]]
    for (a, b) in m.edges:
        a2, b2 = sorted((p[a], p[b]))
        for nm in ("L", "M"):
            e1, e2 = m.eq_by[f"{nm}_{a}_{b}"], m.eq_by[f"{nm}_{a2}_{b2}"]
            perm[e1["off"] + np.arange(e1["n"])] = e2["off"] + np.arange(e2["n"])
    assert perm.min() >= 0 and len(np.unique(perm)) == m.neq
    return perm


def orbits_of_rows(n, perms):
    parent = np.arange(n)

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for perm in perms:
        for i in range(n):
            a, b = find(i), find(int(perm[i]))
            if a != b:
                parent[max(a, b)] = min(a, b)
    root = np.array([find(i) for i in range(n)])
    _, idx = np.unique(root, return_inverse=True)
    return idx


def solve_sym(cfg, tol=1e-9, max_iter=200, threads=1, verbose=False, nosym=False):
    import clarabel
    t0 = time.time()
    m = tby.ModelY(cfg)                 # two-point terms (keys zonal, minor_deg) are allowed; variance blocks do not occur
    assert all(s == 1 for s in m.sizes), "tbsym.py: every point must be a class of its own"
    assert not any(blk.get("kind") == "scalar" for blk in m.psd), "tbsym.py: plain cells only (no multipliers)"
    grp = [tuple(range(m.C))] if nosym else automorphisms(cfg)
    C = m.C
    perms = [row_perm(m, p) for p in grp if any(p[i] != i for i in range(C))]
    idx = orbits_of_rows(m.neq, perms) if perms else np.arange(m.neq)
    nred = int(idx.max()) + 1
    R = sp.csr_matrix((np.ones(m.neq), (np.arange(m.neq), idx)), shape=(m.neq, nred))
    # representative blocks
    rep_cls = [min(p[a] for p in grp) == a for a in range(C)]
    rep_pair = lambda a, b: min(tuple(sorted((p[a], p[b]))) for p in grp) == (a, b)
    rep_tr = lambda tr: min(tuple(sorted(p[q] for q in tr)) for p in grp) == tuple(tr)
    keep = []
    for blk in m.psd:
        kind = blk.get("kind")
        if kind == "root":
            ok = rep_cls[blk["root"]]
        elif kind == "gram":
            ok = rep_tr(blk["tr"])
        elif kind == "minor":
            ok = rep_pair(*blk["edge"])
        elif kind == "zonal":
            ok = True                                       # one matrix over the classes per degree: invariant as a whole
        else:
            raise SystemExit(f"unknown block kind {kind}")
        if ok:
            keep.append(blk)
    cols = np.concatenate([blk["off"] + np.arange(blk["n"] * (blk["n"] + 1) // 2) for blk in keep])
    BPr = (m.BP[:, cols].T @ R).tocsr()                         # (kept psd scalars, nred)
    cpr = m.cpsd[cols]
    # equality constraints: independent subset of BF^T R yhat = c_free
    AF = (m.BF.T @ R).toarray()
    bF = m.cfree.copy()
    if not nosym:
        key = np.round(np.concatenate([AF, bF[:, None]], axis=1), 9)
        _, first = np.unique(key, axis=0, return_index=True)
        first = np.sort(first)
        AF, bF = AF[first], bF[first]
        Q, Rq, piv = sla.qr(AF.T, mode="economic", pivoting=True)
        dg = np.abs(np.diag(Rq))
        rank = int(np.sum(dg > 1e-9 * dg[0]))
        sel = np.sort(piv[:rank])
        # consistency of the dropped rows
        drop = np.sort(piv[rank:])
        if len(drop):
            coef, *_ = np.linalg.lstsq(AF[sel].T, AF[drop].T, rcond=None)
            incons = float(np.max(np.abs(coef.T @ bF[sel] - bF[drop])))
            resid = float(np.max(np.abs(AF[sel].T @ coef - AF[drop].T)))
        else:
            incons = resid = 0.0
        AFs, bFs = AF[sel], bF[sel]
    else:
        AFs, bFs, incons, resid = AF, bF, 0.0, 0.0
    A = sp.vstack([sp.csc_matrix(AFs), -BPr], format="csc")
    b = np.concatenate([bFs, -cpr])
    q = np.asarray(R.T @ m.rhs).ravel()
    cones = [clarabel.ZeroConeT(len(bFs))] + [clarabel.PSDTriangleConeT(blk["n"]) for blk in keep]
    st = clarabel.DefaultSettings()
    st.verbose = verbose
    st.max_iter = max_iter
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    st.reduced_tol_gap_abs = st.reduced_tol_gap_rel = st.reduced_tol_feas = max(tol, 1e-8)
    st.max_threads = threads
    st.chordal_decomposition_enable = False
    t_build = time.time() - t0
    t1 = time.time()
    sol = clarabel.DefaultSolver(sp.csc_matrix((nred, nred)), q, A, b, cones, st).solve()
    t_solve = time.time() - t1
    ref = float(cfg.get("reference", float("nan")))
    rec = {"kind": "n16-typed-bound-sym", "name": cfg.get("name"), "N": m.N, "D": m.D, "group_order": len(grp),
           "status": str(sol.status), "iterations": int(sol.iterations),
           "bound": float(sol.obj_val), "bound_dual": float(sol.obj_val_dual), "reference": ref,
           "minus_ref": float(sol.obj_val) - ref, "dual_minus_ref": float(sol.obj_val_dual) - ref,
           "r_prim": float(sol.r_prim), "r_dual": float(sol.r_dual),
           "equations_full": m.neq, "equations_reduced": nred, "free_constraints": int(len(bFs)), "free_inconsistency": incons,
           "free_dependence_residual": resid, "psd_blocks_full": len(m.psd), "psd_blocks_kept": len(keep),
           "psd_scalar_full": m.npsd, "psd_scalar_kept": int(len(cols)),
           "triple_orbits": int(sum(1 for tr in m.triples if rep_tr(tr))), "pair_orbits": int(sum(1 for e in m.edges if rep_pair(*e))),
           "pair_extra": bool(cfg.get("pair_extra")), "meta": cfg.get("meta"), "zonal": int(cfg.get("zonal", 0)),
           "build_s": round(t_build, 2), "solve_s": round(t_solve, 2), "tolerance": tol,
           "maxrss_mb": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
           "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    return rec


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("config")
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--max-iter", type=int, default=200)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--nosym", action="store_true")
    ap.add_argument("--over", action="append", default=[])
    a = ap.parse_args()
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    rec = solve_sym(cfg, a.tol, a.max_iter, a.threads, a.verbose, a.nosym)
    json.dump(rec, sys.stdout, indent=1, default=float)
