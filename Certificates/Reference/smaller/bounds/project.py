"""Smaller floating search for the standard typed three-point certificates.

The Clarabel solve eliminates the identities for constants and univariate
shares. All arrays returned to the caller have the original layout. Only
exact/check16.py can verify the resulting lower bound.
"""

import sys, time, json, argparse
from pathlib import Path

BASE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(BASE / "src"))

import numpy as np, scipy.sparse as sp
import tby, tb2, tbx, enum16solve
import clarabel


def compress(m, mode):
    if m.ngrid or m.D not in (4, 6):
        raise ValueError("Expected D=4 or D=6 with SOS minorants")
    if mode not in ("full", "a1", "a2", "b1", "c2", "e1"):
        raise ValueError(mode)
    r = m.neq
    indices = []
    block = []
    for b in m.psd:
        idx = np.arange(b["n"])
        if b["kind"] == "gram":
            e = np.array(tb2.mexps(b["deg"]))
            nz = (e != 0).sum(1)
            mx = np.max(e, axis=1)
            su = e.sum(1)
            if b["weight"] == "one":
                if "a" in mode:
                    idx = idx[(nz <= 1) | (mx <= 1)]
                elif "b" in mode:
                    idx = idx[(nz <= 1) | (su <= 2)]
                elif "c" in mode:
                    idx = idx[nz <= 1]
                elif "e" in mode:
                    idx = idx[(su <= 2)]
            elif b["weight"] != "det":
                if "1" in mode:
                    idx = idx[su <= 1]
                elif "2" in mode:
                    idx = idx[mx <= 1]

        if len(idx):
            block.append((len(idx), b))
            i, j = np.tril_indices(len(idx))
            u = idx[i]
            v = idx[j]
            indices.append(b["off"] + u * (u + 1) // 2 + v)
    cp = np.concatenate(indices)
    G = m.BP[:, cp].tocsr()
    # Remove numerical noise in structurally zero rows. The final bound
    # charges every residual against the full, unreduced coefficient model.
    G.data[np.abs(G.data) < 1e-12] = 0
    G.eliminate_zeros()
    rows = (G.getnnz(axis=1) > 0) | (m.BF.getnnz(axis=1) > 0) | (m.rhs != 0)
    # For each eliminated equality, choose one moment as pivot. The
    # constant of each triple comes first. The constant share fixes the
    # mass of each pair. A repeated pair has a single share, so pivot on
    # just one occurrence and retain all remaining moment differences.
    inv = np.full(m.nfree, -1)
    for t in m.triples:
        a, b, c = t
        tag = "_".join(map(str, t))
        o = m.eq_by["T_" + tag]["off"]
        inv[m.free["c_" + tag][0]] = o
        for p, (u, v, w) in enumerate(((a, b, c), (a, c, b), (b, c, a))):
            cols = m.share_cols(u, v, w)
            for i, j in enumerate(cols):
                if i == 0:
                    if j >= 0:
                        inv[j] = m.eq_by[f"L_{u}_{v}"]["off"]
                else:
                    inv[j] = o + m.rowid[tuple(i if z == p else 0 for z in range(3))]
    sf = np.flatnonzero(inv >= 0)
    sf2 = np.flatnonzero(inv < 0)
    piv = inv[sf]
    assert len(set(piv)) == len(piv) and np.all(rows[piv])
    rows[piv] = False
    allow = np.flatnonzero(rows)
    A = m.BF[piv][:, sf].T.tocsr()
    if len(sf):
        B = sp.diags(1 / A.diagonal()).tocsr()
        for _ in range(9):
            Ip = sp.eye(len(sf), format="csr") - B @ A
            if Ip.nnz == 0 or abs(Ip).max() < 1e-11:
                break
            B = B + Ip @ B
        assert abs(sp.eye(len(sf), format="csr") - B @ A).max() < 1e-10
    else:
        B = A
    # Parameterise the full moment vector as fixed + P @ x.
    fixed = np.zeros(r)
    fixed[piv] = B @ m.cfree[sf]
    deps = -(B @ m.BF[allow][:, sf].T).tocoo()
    P = sp.coo_matrix(
        (
            np.r_[np.ones(len(allow)), deps.data],
            (np.r_[allow, piv[deps.row]], np.r_[np.arange(len(allow)), deps.col]),
        ),
        shape=(r, len(allow)),
    ).tocsr()
    assert abs(m.BF[:, sf].T @ P).max() < 1e-11 if len(sf) else True
    b = np.r_[m.cfree[sf2] - fixed @ m.BF[:, sf2], fixed @ G - m.cpsd[cp]]
    mat = sp.vstack([m.BF[:, sf2].T @ P, -G.T @ P], format="csc")
    obj = np.asarray(P.T @ m.rhs)
    cones = ([clarabel.ZeroConeT(len(sf2))] if len(sf2) else []) + [
        clarabel.PSDTriangleConeT(k) for k, bk in block
    ]
    cf = m.rhs @ fixed

    def unpack(sol):
        x, z = np.array(sol.x), np.array(sol.z)
        vpsd = np.zeros(m.npsd)
        vpsd[cp] = z[len(sf2) :]
        vf = np.zeros(m.nfree)
        vf[sf2] = -z[: len(sf2)]
        vf[sf] = B.T @ (m.rhs[piv] - G[piv] @ vpsd[cp] - m.BF[piv] @ vf)
        return P @ x + fixed, vf, vpsd

    return mat, obj, b, cones, cf, unpack


def solve(m, threads=1, tol=1e-8, max_iter=200, verbose=False, mode="full"):
    t = time.perf_counter()
    A, q, b, cones, c0, unpack = compress(m, mode)
    st = clarabel.DefaultSettings()
    st.max_threads = threads
    st.verbose = verbose
    st.max_iter = max_iter
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
    st.reduced_tol_gap_abs = st.reduced_tol_gap_rel = st.reduced_tol_feas = max(
        tol, 1e-8
    )
    st.chordal_decomposition_enable = False
    n = A.shape[1]
    t2 = time.perf_counter()
    s = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, A, b, cones, st).solve()
    dt = time.perf_counter() - t2
    y, vf, vp = unpack(s)
    return dict(
        y=y,
        vfree=vf,
        vpsd=vp,
        mu=np.zeros(0),
        slack=np.zeros(0),
        mom=m.BP.T @ y - m.cpsd,
        status=str(s.status),
        solve_s=dt,
        iterations=int(s.iterations),
        r_prim=float(s.r_prim),
        r_dual=float(s.r_dual),
        tol=tol,
        tol_reduced=max(1e-8, tol),
        obj_val=float(s.obj_val + c0),
        obj_val_dual=float(s.obj_val_dual + c0),
        res_moment_eq=float(np.max(np.abs(m.BF.T @ y - m.cfree))),
        projected=dict(
            mode=mode, neq=n, rows=A.shape[0], nnz=A.nnz, setup_s=round(t2 - t, 3)
        ),
    )


def run(cfg, mode="full", threads=1, tol=1e-8, max_iter=200, verbose=False, save=None):
    """Same output as tby.run. Use one run per process at a time."""
    old = tbx.solve_clarabel
    try:
        tbx.solve_clarabel = lambda *args: solve(*args, mode=mode)
        rec, m, sol = tby.run(cfg, "clarabel", threads, tol, max_iter, verbose, save)
        rec["projected"] = sol["projected"]
        return rec, m, sol
    finally:
        tbx.solve_clarabel = old


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("cell", help="Graph key or existing .json configuration")
    p.add_argument(
        "--D", type=int, choices=(4, 6), default=4, help="Degree for graph keys"
    )
    p.add_argument("--top", default="717/1000", help="Maximum product for graph keys")
    p.add_argument(
        "--mode", default="full", choices=("full", "a1", "a2", "b1", "c2", "e1")
    )
    p.add_argument("--threads", type=int, default=1)
    p.add_argument("--tol", type=float, default=1e-8)
    p.add_argument("--save", help="Solution .npz for mkcert.py --sol")
    p.add_argument("--config-out", help="Also write configuration JSON")
    p.add_argument("--verbose", action="store_true")
    a = p.parse_args()
    if a.cell.endswith(".json"):
        cfg = json.loads(Path(a.cell).read_text())
    else:
        enum16solve.TOP = a.top
        enum16solve.THETA = "3/10"
        cfg = enum16solve.make_cfg(a.cell, a.D)
    if a.config_out:
        Path(a.config_out).write_text(json.dumps(cfg, indent=2) + "\n")
    rec, m, sol = run(cfg, a.mode, a.threads, a.tol, verbose=a.verbose, save=a.save)
    print(json.dumps(rec, indent=2, default=float))
