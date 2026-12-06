"""Repair of a floating-point solution before it is rounded: the linear identities of the program are solved again by
Newton's method in the factors of the PSD blocks.  Floating point; nothing here is trusted (see certlib.py).

The program of tb2.py / tby.py asks for PSD matrices G_j and free numbers v with
        AP svec(G) + AF v = rhs                                   (the coefficient equations of all identities).
A solver returns them up to its tolerance, and what the equations miss is what an exact certificate loses.  With
G_j = Y_j Y_j^T the equations are quadratic in (Y, v); each step solves the linearized equations with the correction of
least Euclidean norm:
        N mu = -r,      N = AF AF^T + sum_j A_j W_j A_j^T,      W_j: S -> 2 (S G_j + G_j S),
        dv = AF^T mu,   dY_j = 2 smat(A_j^T mu) Y_j.
The matrices stay PSD because they stay of the form Y Y^T.  A correction of least norm in Y moves a block mostly inside its
range, which is where the moment matrices of the other side of the program vanish, so the objective changes little.
"""
import time

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp

from certlib import S2, svec, tri_index, unsvec_batch


def svec_batch(M):
    n = M.shape[1]
    iu, ju = tri_index(n)
    R = M[:, iu, ju].copy()
    R[:, iu != ju] *= S2
    return R


def residual(AP, AF, rhs, blocks, Ys, vfree):
    vpsd = np.zeros(AP.shape[1])
    for (off, n), Y in zip(blocks, Ys):
        vpsd[off:off + n * (n + 1) // 2] = svec(Y @ Y.T)
    return AP @ vpsd + AF @ vfree - rhs, vpsd


def newton(AP, AF, rhs, blocks, Ys, vfree, iters=4, ridge=1e-12, cpsd=None, cfree=None, log=print, stop=1e-15, chunk=2000, Ps=None):
    """Newton steps of least norm for the equations AP svec(Y Y^T) + AF v = rhs.

    AP (neq, npsd), AF (neq, nfree): sparse; blocks: list of (offset, order) of the PSD blocks in the columns of AP;
    Ys: list of factors (order, rank); vfree: the free numbers.  Returns (Ys, vfree, history).

    Ps (optional): for every block None or an orthogonal projector P.  Then the block is kept of the form P G P: its factor
    is projected at the start and all corrections stay in the range of P (a block that has to vanish on given vectors,
    see `symcert.py --sharp`)."""
    AP = sp.csc_matrix(AP)
    AF = sp.csr_matrix(AF)
    neq = AP.shape[0]
    Ys = [np.array(Y, float) for Y in Ys]
    if Ps is None:
        Ps = [None] * len(Ys)
    Ys = [Y if P is None else P @ Y for Y, P in zip(Ys, Ps)]
    vfree = np.array(vfree, float)
    hist = []
    obj = lambda vpsd: float((cpsd @ vpsd if cpsd is not None else 0.0) + (cfree @ vfree if cfree is not None else 0.0))
    for it in range(iters + 1):
        t0 = time.time()
        r, vpsd = residual(AP, AF, rhs, blocks, Ys, vfree)
        rec = dict(iteration=it, residual_max=float(np.max(np.abs(r))), residual_l1=float(np.sum(np.abs(r))), objective=obj(vpsd))
        hist.append(rec)
        log(f"   refine {it}: max |residual| {rec['residual_max']:.3e}, sum {rec['residual_l1']:.3e}, objective {rec['objective']:.12f}")
        if it == iters or rec["residual_max"] <= stop:
            break
        N = (AF @ AF.T).toarray()
        for (off, n), Y, P in zip(blocks, Ys, Ps):
            tri = n * (n + 1) // 2
            Aj = AP[:, off:off + tri].tocsr()
            rows = np.unique(Aj.nonzero()[0])
            if len(rows) == 0:
                continue
            G = Y @ Y.T
            Ad = Aj[rows].toarray()
            WA = np.empty_like(Ad)
            for s in range(0, len(rows), chunk):
                S = unsvec_batch(Ad[s:s + chunk], n)
                if P is not None:
                    S = P @ S @ P
                SG = S @ G
                WA[s:s + chunk] = svec_batch(2.0 * (SG + SG.transpose(0, 2, 1)))
            N[np.ix_(rows, rows)] += WA @ Ad.T
        dg = float(np.mean(np.diag(N)))
        mu = None
        rg = ridge
        while mu is None:
            try:
                cf = sla.cho_factor(N + rg * dg * np.eye(neq), lower=True, check_finite=False)
                mu = sla.cho_solve(cf, -r, check_finite=False)
                # one step of iterative refinement of the linear solve
                mu += sla.cho_solve(cf, -r - N @ mu, check_finite=False)
            except sla.LinAlgError:
                rg *= 100.0
                if rg > 1e-2:
                    raise
        del N
        vfree = vfree + AF.T @ mu
        w = AP.T @ mu
        for j, ((off, n), Y, P) in enumerate(zip(blocks, Ys, Ps)):
            tri = n * (n + 1) // 2
            Sm = unsvec_batch(w[None, off:off + tri], n)[0]
            if P is not None:
                Sm = P @ Sm @ P
            Ys[j] = Y + 2.0 * (Sm @ Y)
        rec["step_s"] = round(time.time() - t0, 2)
        rec["ridge"] = rg
    return Ys, vfree, hist
