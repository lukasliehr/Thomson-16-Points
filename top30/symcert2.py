"""symcert2.py = N16/exact/symcert.py with the two-point terms (blocks Z_n, key "zonal") added, for the cells of the top
(1 December 2026).  Three changes against exact/symcert.py, which is left as it is: (1) reduce_model keeps the blocks
Z_n, as tbsym.py does (one matrix over the classes per degree; a relabelling permutes its rows and columns, so the block
is mapped to itself); (2) block_image transports such a block by the permutation of the classes, so that expand()
averages it over the group; (3) a record of the solve in the format of tbsym.py is printed on the standard output, so
that this program can take the place of tbsym.py for a cell of top30 (runsymc.sh).  It imports certlib, refine, tb2 and
tby from N16/exact.  Use --refine 0 for cells of 26,000 reduced equations (the repair builds dense matrices).

Exact certificate for a cell that is invariant under a group of relabellings (every point a class of its own): solve the
reduced program of N16/src/tbsym.py, repair it, expand the invariant solution to ALL triple types and write a certificate
of the general format.  check16.py knows nothing about the group: it checks the expanded certificate like any other.
Floating point search layer: nothing here is trusted.

    python symcert.py CFG.json OUT.cert.json.gz [--sharp] [--refine 4] [--tol 1e-9] [--bits 60]
                      [--save-red FILE.npz] [--load-red FILE.npz]

The reduced program (Lemma 9 of STRATEGY.md): one multiplier per orbit of coefficient equations, y = R yhat, and one PSD
block per orbit of blocks.  Its dual solution (z for the representative blocks, lam for an independent subset of the free
columns) satisfies the identities summed over the orbits,  R^T (BP z + BF lam - rhs) = 0.  The average of its transports,
        vbar = (1/|Gamma|) sum_gamma gamma . (z, lam),
satisfies every identity of the full program, has PSD blocks and the same objective.  In the average the shares keep their
constant coefficients (the model of tb2.py fixes a gauge that is not invariant; the certificate format has no gauge), and
the pair polynomials H and the constants of the triple types are not needed: the checker derives them.

--sharp (penalized cells whose penalty vanishes at a configuration X0 of the cell, read from `pair_extra`).  If the bound
equals the value at X0, every term of the proof vanishes there: every sum of squares at the inner products of X0, every
rooted form at X0, and f - K at the inner products of X0.  So every PSD block of such a certificate is zero on known vectors
(the moments of X0).  With --sharp the repair keeps all blocks zero on these vectors.  Then ANY solution of the identities
has the value at X0 as its bound, and the accuracy of the solver does not matter any more: its solution is only the starting
point of Newton's method.  Whether such a solution exists is not known in advance (it exists exactly if the relaxation is
exact on the cell and its dual is attained); the repair shows it by converging, and the checker by the bound it computes.
"""
import argparse
import json
import os
import resource
import sys
import time

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "exact"))
import certlib  # noqa: E402
import refine  # noqa: E402
import tb2  # noqa: E402
import tby  # noqa: E402

VAR = {(0, 1): 0, (0, 2): 1, (1, 2): 2}


# ------------------------------------------------------------------------------ copied from N16/src/tbsym.py (unchanged)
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


def triple_image(tr, p):
    """The image of a triple type under the relabelling p: (sorted image, map old variable -> new variable)."""
    img = [p[q] for q in tr]
    order = sorted(range(3), key=lambda q: img[q])
    tr2 = tuple(img[q] for q in order)
    pos = [order.index(q) for q in range(3)]
    vmap = [VAR[tuple(sorted((pos[i], pos[j])))] for (i, j) in ((0, 1), (0, 2), (1, 2))]
    return tr2, vmap


def row_perm(m, p):
    """The permutation of the equations induced by the relabelling p (all classes of size one)."""
    perm = -np.ones(m.neq, dtype=np.int64)
    E = np.array(m.exps)
    for tr in m.triples:
        tr2, vmap = triple_image(tr, p)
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


# ------------------------------------------------------------------------------ transport of the blocks
def block_image(m, blk, p):
    """The image of a PSD block of the model under the relabelling p: (name of the image block, index map pi) such that the
    transported matrix is  M'[pi[i], pi[j]] = M[i, j]."""
    kind = blk["kind"]
    if kind == "root":
        a, k = blk["root"], blk["k"]
        img = m.Fblk[p[a]][k]
        where = {f: j for j, f in enumerate(img["feats"])}
        pi = np.array([where[("g", 0) if bb == "g" else (p[bb], i)] for bb, i in blk["feats"]])
        return img["name"], pi
    if kind == "gram":
        tr2, vmap = triple_image(blk["tr"], p)
        w = blk["weight"]
        w2 = w if w in ("one", "det") else w[:2] + str(vmap[int(w[2])])
        E = tb2.mexps(blk["deg"])
        where = {e: j for j, e in enumerate(E)}
        pi = []
        for e in E:
            e2 = [0, 0, 0]
            for old in range(3):
                e2[vmap[old]] = e[old]
            pi.append(where[tuple(e2)])
        return "G_" + "_".join(map(str, tr2)) + "_" + w2, np.array(pi)
    if kind == "minor":
        a, b = blk["edge"]
        a2, b2 = sorted((p[a], p[b]))
        return f"S_{a2}_{b2}_" + ("mlo" if blk["sign"] > 0 else "mhi"), np.arange(blk["n"])
    if kind == "zonal":                                      # Z_n over the classes: M'[p a, p b] = M[a, b], the same block
        return blk["name"], np.array(p)
    raise SystemExit(f"symcert.py: no transport for a block of kind {kind}")


def reduce_model(m, cfg, log):
    """The reduced program as in tbsym.py, with everything that the expansion needs."""
    grp = automorphisms(cfg)
    C = m.C
    perms = [row_perm(m, p) for p in grp if any(p[i] != i for i in range(C))]
    idx = orbits_of_rows(m.neq, perms) if perms else np.arange(m.neq)
    nred = int(idx.max()) + 1
    R = sp.csr_matrix((np.ones(m.neq), (np.arange(m.neq), idx)), shape=(m.neq, nred))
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
            raise SystemExit(f"symcert2.py: block kind {kind} is not supported (multipliers)")
        if ok:
            keep.append(blk)
    cols = np.concatenate([blk["off"] + np.arange(blk["n"] * (blk["n"] + 1) // 2) for blk in keep])
    BPr = (m.BP[:, cols].T @ R).tocsr()                         # (kept PSD scalars, nred)
    bF = m.cfree.copy()
    if os.environ.get("SYMCERT2_DENSE", "") == "1":             # the path of exact/symcert.py and tbsym.py (11 GB, 13 minutes
        AF = (m.BF.T @ R).toarray()                             # for a group of order two); kept for comparison
        key = np.round(np.concatenate([AF, bF[:, None]], axis=1), 9)
        _, first = np.unique(key, axis=0, return_index=True)
        first = np.sort(first)
        AF1, bF1 = AF[first], bF[first]
        Qm, Rq, piv = sla.qr(AF1.T, mode="economic", pivoting=True)
    else:
        # The same selection without dense copies of all free columns (1 December 2026): equal rows are found on the
        # sparse matrix (same rounding to 9 places, first occurrence kept), only the different rows are made dense,
        # and the pivoted QR is asked for R and the pivots only.  Same `first`, same pivots, same reduced program.
        AFsp = (m.BF.T @ R).tocsr()
        AFsp.sum_duplicates()
        AFsp.sort_indices()
        seen, first = set(), []
        ip, ix, dt = AFsp.indptr, AFsp.indices, AFsp.data
        for i in range(AFsp.shape[0]):
            v = np.round(dt[ip[i]:ip[i + 1]], 9)
            nz = v != 0
            k = (ix[ip[i]:ip[i + 1]][nz].tobytes(), v[nz].tobytes(), round(float(bF[i]), 9) + 0.0)
            if k not in seen:
                seen.add(k)
                first.append(i)
        first = np.array(first)
        del seen
        AF1, bF1 = AFsp[first].toarray(), bF[first]
        Rq, piv = sla.qr(AF1.T, mode="r", pivoting=True)
    dg = np.abs(np.diag(Rq))
    rank = int(np.sum(dg > 1e-9 * dg[0]))
    sel = np.sort(piv[:rank])
    fidx = first[sel]                                           # the free columns of the model that are kept
    log(f"   group of order {len(grp)}; {m.neq} equations in {nred} orbits; {len(keep)} of {len(m.psd)} PSD blocks; "
        f"{len(fidx)} of {m.nfree} free columns")
    return dict(grp=grp, R=R, nred=nred, keep=keep, cols=cols, BPr=BPr, AFs=sp.csr_matrix(AF1[sel]), bFs=bF1[sel], fidx=fidx,
                cpr=m.cpsd[cols], q=np.asarray(R.T @ m.rhs).ravel())


def solve_clarabel(red, tol, max_iter, threads, verbose):
    import clarabel
    A = sp.vstack([sp.csc_matrix(red["AFs"]), -red["BPr"]], format="csc")
    b = np.concatenate([red["bFs"], -red["cpr"]])
    cones = [clarabel.ZeroConeT(len(red["bFs"]))] + [clarabel.PSDTriangleConeT(blk["n"]) for blk in red["keep"]]
    st = clarabel.DefaultSettings()
    st.verbose = verbose
    st.max_iter = max_iter
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    st.reduced_tol_gap_abs = st.reduced_tol_gap_rel = st.reduced_tol_feas = max(tol, 1e-8)
    st.max_threads = threads
    st.chordal_decomposition_enable = False
    t1 = time.time()
    sol = clarabel.DefaultSolver(sp.csc_matrix((red["nred"], red["nred"])), red["q"], A, b, cones, st).solve()
    z = np.array(sol.z)
    nf = len(red["bFs"])
    return dict(status=str(sol.status), iterations=int(sol.iterations), solve_s=time.time() - t1, yhat=np.array(sol.x),
                lam=-z[:nf], zpsd=z[nf:], obj=float(sol.obj_val), obj_dual=float(sol.obj_val_dual),
                r_prim=float(sol.r_prim), r_dual=float(sol.r_dual), solver="clarabel " + clarabel.__version__)


def expand(m, red, Ys, lam, log):
    """The group average: factors of ALL PSD blocks of the model (by name, in the scaling of the model) and all shares."""
    grp = red["grp"]
    ng = len(grp)
    by_name = {blk["name"]: blk for blk in m.psd}
    acc, single = {}, {}
    for blk, Y in zip(red["keep"], Ys):
        for p in grp:
            name, pi = block_image(m, blk, p)
            Yt = np.zeros_like(Y)
            Yt[pi] = Y
            if name not in acc:
                acc[name], single[name] = [], True
            acc[name].append(Yt)
    factors = {}
    nmulti = 0
    for name, lst in acc.items():
        if len(lst) == 1:
            factors[name] = lst[0] / np.sqrt(ng)
        else:                                                    # a block with a stabilizer: average, then factor again
            G = sum(Y @ Y.T for Y in lst) / ng
            factors[name] = certlib.psd_factor(G)
            nmulti += 1
    missing = [blk["name"] for blk in m.psd if blk["name"] not in factors]
    assert not missing, f"blocks without an image: {missing[:3]}"
    # shares: the solution has the values lam on the free columns fidx and zero on the others
    vfree = np.zeros(m.nfree)
    vfree[red["fidx"]] = lam
    sh = certlib.shares_of(m, vfree)
    out = {key: np.zeros(m.D + 1) for key in sh}
    for (a, b, c), v in sh.items():
        if not np.any(v):
            continue
        for p in grp:
            a2, b2 = sorted((p[a], p[b]))
            out[(a2, b2, p[c])] += v / ng
    log(f"   expanded to {len(factors)} PSD blocks ({nmulti} with a stabilizer) and {len(out)} shares")
    return factors, out


def centre_configuration(cfg, N):
    """The configuration at which the penalty of a penalized cell vanishes: its Gram matrix is read from `pair_extra`
    (-c (t - t0)^2 for every pair), its points from the three largest eigenvalues.  Returns (points, Gram matrix)."""
    G0 = np.eye(N)
    for key, pol in cfg["pair_extra"].items():
        a, b = map(int, key.split(","))
        G0[a, b] = G0[b, a] = float(pol[1]) / (2.0 * -float(pol[2]))
    w, V = np.linalg.eigh(G0)
    X = V[:, -3:] * np.sqrt(w[-3:])
    X /= np.linalg.norm(X, axis=1)[:, None]
    return X, G0, float(np.max(np.abs(X @ X.T - G0)))


def kernel_projectors(m, keep, X, G0, log):
    """For every kept block the projector onto the complement of the vectors on which an optimal block vanishes if the
    bound is attained at the configuration X (complementary slackness with the point measure at X):
      sum of squares of a triple type: the basis at the three inner products of X (if the weight is positive there);
      rooted block (a, k): real and imaginary part of  w = [k = 0] e_g + sum_y phi(y) zeta_y^k  (root: the point a);
      minorant blocks of a pair: the basis T_j(xi) at xi of s = sqrt(2 - 2 t_ab)."""
    Ps, nvec = [], 0
    for blk in keep:
        kind = blk["kind"]
        vecs = []
        if kind == "gram":
            a, b, c = tr = blk["tr"]
            bl = [q for q in m.tinfo[tr]["blocks"] if q["name"] == blk["name"]][0]
            pt = (np.array([G0[a, b]]), np.array([G0[a, c]]), np.array([G0[b, c]]))
            if float(m.weight(tr, bl, *pt)[0]) > 1e-6:
                vecs.append(m.basis(tr, bl["E"], *pt)[:, 0])
        elif kind == "root":
            a, k = blk["root"], blk["k"]
            e1 = np.cross(X[a], [1.0, 0.3, -0.2]); e1 /= np.linalg.norm(e1)
            e2 = np.cross(X[a], e1)
            w = np.zeros(blk["n"], complex)
            if k == 0:
                w[0] += 1.0
            for y in range(m.N):
                if y != a:
                    w += m.phi(a, y, k, np.array([G0[a, y]]))[0] * (X[y] @ e1 + 1j * (X[y] @ e2)) ** k
            vecs.append(w.real)
            if k > 0:
                vecs.append(w.imag)
        elif kind == "minor":
            a, b = blk["edge"]
            sb = m.eq_by[f"M_{a}_{b}"]["sbox"]
            xi = tb2.box_coord(sb, np.array([np.sqrt(2.0 - 2.0 * G0[a, b])]))
            vecs.append(tb2.cheb(blk["n"] - 1, xi)[:, 0])
        vecs = [v for v in vecs if np.linalg.norm(v) > 1e-12]
        if not vecs:
            Ps.append(None)
            continue
        Qm, _ = np.linalg.qr(np.array(vecs).T)
        Ps.append(np.eye(blk["n"]) - Qm @ Qm.T)
        nvec += Qm.shape[1]
    log(f"   sharp: {nvec} vectors in {sum(P is not None for P in Ps)} of {len(keep)} blocks")
    return Ps


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("config")
    ap.add_argument("out")
    ap.add_argument("--over", action="append", default=[])
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--max-iter", type=int, default=200)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--refine", type=int, default=4)
    ap.add_argument("--bits", type=int, default=60)
    ap.add_argument("--tau-bits", type=int, default=40)
    ap.add_argument("--save-red", default=None)
    ap.add_argument("--load-red", default=None)
    ap.add_argument("--sharp", action="store_true",
                    help="keep every block zero on the moments of the centre of the penalty (a bound that is attained there)")
    a = ap.parse_args()
    log = lambda *x: print(*x, file=sys.stderr, flush=True)
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    t0 = time.time()
    m = tby.ModelY(cfg)
    assert all(s == 1 for s in m.sizes), "symcert.py: every point must be a class of its own"
    red = reduce_model(m, cfg, log)
    t1 = time.time()
    if a.load_red:
        zf = np.load(a.load_red)
        assert np.array_equal(zf["fidx"], red["fidx"]), "the saved reduced solution belongs to another reduction"
        sol = dict(status=str(zf["status"]), iterations=int(zf["iterations"]), solve_s=0.0, yhat=zf["yhat"], lam=zf["lam"],
                   zpsd=zf["zpsd"], obj=float(zf["obj"]), obj_dual=float(zf["obj_dual"]), solver=str(zf["solver"]),
                   r_prim=float(zf["r_prim"]), r_dual=float(zf["r_dual"]))
    else:
        sol = solve_clarabel(red, a.tol, a.max_iter, a.threads, a.verbose)
        if a.save_red:
            np.savez_compressed(a.save_red, fidx=red["fidx"], **{k: v for k, v in sol.items()})
    t2 = time.time()
    ref = float(cfg.get("reference", "nan"))
    log(f"{cfg.get('name')}: {sol['solver']} status {sol['status']}, {sol['iterations']} iterations, {sol['solve_s']:.1f} s; "
        f"moment side {sol['obj'] - ref:+.3e}, certificate side {sol['obj_dual'] - ref:+.3e} (minus reference)")
    # the reduced equations:  BPr^T z + AFs^T lam = q
    blocks, off = [], 0
    for blk in red["keep"]:
        blocks.append((off, blk["n"]))
        off += blk["n"] * (blk["n"] + 1) // 2
    Ys = []
    for (o, n) in blocks:
        Mx = tb2.unsvec(sol["zpsd"][o:o + n * (n + 1) // 2], n)
        Y = certlib.psd_factor(Mx)
        Ys.append(Y if Y.shape[1] else np.zeros((n, 1)))
    AP, AFm = red["BPr"].T.tocsc(), red["AFs"].T.tocsr()
    cfree_sel = m.cfree[red["fidx"]]
    Ps = None
    if a.sharp:
        assert not int(cfg.get("zonal", 0)), "symcert2.py --sharp: not written for cells with two-point terms"
        if not cfg.get("pair_extra"):
            raise SystemExit("symcert.py --sharp: the cell has no penalty (pair_extra), so no centre is known")
        Xc, G0, err = centre_configuration(cfg, m.N)
        log(f"   sharp: centre of the penalty as a configuration, largest error of its Gram matrix {err:.2e}; "
            f"its energy minus the reference {float(np.sum((2 - 2 * G0[np.triu_indices(m.N, 1)]) ** -0.5)) - ref:+.3e}")
        Ps = kernel_projectors(m, red["keep"], Xc, G0, log)
    Ys, lam, hist = refine.newton(AP, AFm, red["q"], blocks, Ys, sol["lam"], iters=a.refine, cpsd=red["cpr"], cfree=cfree_sel, log=log, Ps=Ps)
    t3 = time.time()
    factors, shares = expand(m, red, Ys, lam, log)
    fc = certlib.floatcert(m, cfg, shares, factors, a.tau_bits)
    prov = dict(program="symcert.py", config=os.path.basename(a.config), overrides=a.over, solver=sol["solver"], solver_status=sol["status"],
                group_order=len(red["grp"]), float_bound_after_repair=hist[-1]["objective"], D=m.D, penalty=fc["penalty"], sharp=bool(a.sharp),
                note="invariant solution of the reduced program, expanded to all triple types")
    count = certlib.write_cert(fc, a.out, a.bits, prov)
    t4 = time.time()
    rec = dict(name=cfg.get("name"), config=a.config, out=a.out, solver=sol["solver"], status=sol["status"], iterations=sol["iterations"],
               reference=ref, moment_side_minus_reference=sol["obj"] - ref, certificate_side_minus_reference=sol["obj_dual"] - ref,
               r_prim=sol["r_prim"], r_dual=sol["r_dual"], refine=hist, after_repair_minus_reference=hist[-1]["objective"] - ref,
               sharp=bool(a.sharp), group_order=len(red["grp"]), equations_full=m.neq, equations_reduced=red["nred"], psd_blocks_full=len(m.psd),
               psd_blocks_kept=len(red["keep"]), bits=a.bits, integers=count, file_bytes=os.path.getsize(a.out),
               seconds=dict(build_and_reduce=round(t1 - t0, 2), solve=round(sol["solve_s"], 2), refine=round(t3 - t2, 2),
                            expand_round_write=round(t4 - t3, 2)),
               maxrss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
               date_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    json.dump(rec, open(a.out + ".mk.json", "w"), indent=1)
    json.dump({"kind": "n16-typed-bound-sym", "program": "symcert2.py", "name": cfg.get("name"), "N": m.N, "D": m.D,
               "group_order": len(red["grp"]), "status": sol["status"], "iterations": sol["iterations"], "bound": sol["obj"],
               "bound_dual": sol["obj_dual"], "reference": ref, "minus_ref": sol["obj"] - ref, "dual_minus_ref": sol["obj_dual"] - ref,
               "factored_minus_ref": hist[-1]["objective"] - ref, "factored_residual_max": hist[-1]["residual_max"],
               "factored_residual_l1": hist[-1]["residual_l1"], "r_prim": sol["r_prim"], "r_dual": sol["r_dual"],
               "equations_full": m.neq, "equations_reduced": red["nred"], "psd_blocks_full": len(m.psd),
               "psd_blocks_kept": len(red["keep"]), "zonal": int(cfg.get("zonal", 0)), "meta": cfg.get("meta"),
               "build_s": round(t1 - t0, 2), "solve_s": round(sol["solve_s"], 2), "cert": a.out, "maxrss_mb": rec["maxrss_mb"],
               "date_utc": rec["date_utc"]}, sys.stdout, indent=1, default=float)
    log(f"written {a.out}: {count} integers, {rec['file_bytes']} bytes; build {t1 - t0:.1f} s, solve {sol['solve_s']:.1f} s, "
        f"refine {t3 - t2:.1f} s, expand and write {t4 - t3:.1f} s, peak {rec['maxrss_mb']:.0f} MB; "
        f"after repair {hist[-1]['objective'] - ref:+.3e} (minus reference)")


if __name__ == "__main__":
    main()
