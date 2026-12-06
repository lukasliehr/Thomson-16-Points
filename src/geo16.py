"""Geometry helpers for 16 points on S^2 (floating point; evidence only, nothing here is a proof).

energy, gradient, Hessian modulo rotations, potentials, hole potential, contact graphs, graph automorphisms and canonical
forms (plain backtracking, no external package), best relabelling distance of two Gram matrices, constrained minimisation
in product cells of inner products.
"""
import itertools
import numpy as np
from scipy.optimize import minimize

N = 16
IU = np.triu_indices(N, 1)
ESTAR = 92.911655302544944


def load_candidate(path="../runs/cand_d3_s1_N16.npz"):
    z = np.load(path)
    return z["Y"], z["Y2"]


def normalize(X):
    return X / np.linalg.norm(X, axis=1, keepdims=True)


def energy(X):
    G = X @ X.T
    n = len(X)
    iu = np.triu_indices(n, 1)
    return float(np.sum((2.0 - 2.0 * G[iu]) ** -0.5))


def energy_grad_flat(x, n=N):
    X = x.reshape(n, 3)
    nr = np.linalg.norm(X, axis=1, keepdims=True)
    Y = X / nr
    D2 = 2.0 - 2.0 * (Y @ Y.T)
    np.fill_diagonal(D2, 1.0)
    P = D2 ** -0.5
    np.fill_diagonal(P, 0.0)
    W = D2 ** -1.5
    np.fill_diagonal(W, 0.0)
    gY = W @ Y
    gX = (gY - np.sum(gY * Y, axis=1, keepdims=True) * Y) / nr
    return 0.5 * P.sum(), gX.ravel()


def relax(X, tol=1e-15):
    r = minimize(energy_grad_flat, X.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=20000, ftol=tol, gtol=1e-13))
    return normalize(r.x.reshape(-1, 3))


def tangent_frames(X):
    """Orthonormal tangent frames: array (n, 2, 3)."""
    n = len(X)
    Fr = np.zeros((n, 2, 3))
    for i in range(n):
        a = np.array([1.0, 0, 0]) if abs(X[i, 0]) < 0.9 else np.array([0, 1.0, 0])
        e1 = a - (a @ X[i]) * X[i]
        e1 /= np.linalg.norm(e1)
        Fr[i, 0] = e1
        Fr[i, 1] = np.cross(X[i], e1)
    return Fr


def grad_tangent(X):
    """Tangential gradient of E in the frames (2n,) ."""
    n = len(X)
    Fr = tangent_frames(X)
    g = np.zeros((n, 3))
    for i in range(n):
        d = X[i] - np.delete(X, i, 0)
        r = np.linalg.norm(d, axis=1)
        g[i] = -(d / r[:, None] ** 3).sum(0)
    return np.einsum("iak,ik->ia", Fr, g).ravel()


def hessian(X):
    """Riemannian Hessian of E on (S^2)^n in tangent frames (2n x 2n), exact formula:
    pair (i,j), d = x_i - x_j, r = |d|, A = 3 d d^T / r^5 - I / r^3;
    diagonal block T_i^T A T_i + (x_i . grad_i-part) correction, off-diagonal - T_i^T A T_j."""
    n = len(X)
    Fr = tangent_frames(X)
    H = np.zeros((2 * n, 2 * n))
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            d = X[i] - X[j]
            r = np.linalg.norm(d)
            A = 3 * np.outer(d, d) / r ** 5 - np.eye(3) / r ** 3
            # curvature term: - <x_i, dE_ij/dx_i> I = - <x_i, -d/r^3> I = (x_i . d) / r^3 I = (r^2/2)/r^3 = 1/(2r)
            H[2 * i:2 * i + 2, 2 * i:2 * i + 2] += Fr[i] @ A @ Fr[i].T + np.eye(2) / (2 * r)
            H[2 * i:2 * i + 2, 2 * j:2 * j + 2] -= Fr[i] @ A @ Fr[j].T
    return H, Fr


def hess_eigs(X):
    H, _ = hessian(X)
    return np.linalg.eigvalsh(H)


def potentials(X):
    n = len(X)
    G = X @ X.T
    P = (2 - 2 * G + np.eye(n)) ** -0.5
    np.fill_diagonal(P, 0)
    return P.sum(1)


def hole_potential(X, nstart=400, seed=0):
    """min over y on the sphere of V(y) = sum_i 1/|y - x_i| (local minimisation from many starts)."""
    rng = np.random.default_rng(seed)

    def fg(y):
        yy = y / np.linalg.norm(y)
        d = yy - X
        r = np.linalg.norm(d, axis=1)
        g = -(d / r[:, None] ** 3).sum(0)
        g = (g - (g @ yy) * yy) / np.linalg.norm(y)
        return (1 / r).sum(), g
    best, arg, vals = np.inf, None, []
    for _ in range(nstart):
        y0 = rng.normal(size=3)
        r = minimize(fg, y0, jac=True, method="BFGS", options=dict(gtol=1e-12))
        vals.append(r.fun)
        if r.fun < best:
            best, arg = r.fun, r.x / np.linalg.norm(r.x)
    return best, arg, np.unique(np.round(vals, 8))


# ----------------------------------------------------------------------------- graphs
def contact(X, theta):
    G = X @ X.T
    A = G >= theta
    np.fill_diagonal(A, False)
    return A


def refine(A, col=None):
    n = len(A)
    col = np.zeros(n, dtype=np.int64) if col is None else np.array(col, dtype=np.int64)
    while True:
        sigs = [(int(col[i]), tuple(sorted(col[A[i]].tolist()))) for i in range(n)]
        rank = {s: r for r, s in enumerate(sorted(set(sigs)))}
        new = np.array([rank[s] for s in sigs], dtype=np.int64)
        if len(set(new.tolist())) == len(set(col.tolist())):
            return new
        col = new


def automorphisms(A, limit=100000):
    """All automorphisms of the graph A (list of permutations p with A[p[i], p[j]] = A[i, j])."""
    n = len(A)
    col = refine(A)
    order = sorted(range(n), key=lambda i: (np.sum(col == col[i]), col[i], i))
    out = []
    p = [-1] * n
    used = [False] * n

    def rec(k):
        if len(out) >= limit:
            return
        if k == n:
            out.append(tuple(p))
            return
        i = order[k]
        for c in range(n):
            if used[c] or col[c] != col[i]:
                continue
            ok = True
            for kk in range(k):
                j = order[kk]
                if A[i, j] != A[c, p[j]]:
                    ok = False
                    break
            if ok:
                p[i] = c
                used[c] = True
                rec(k + 1)
                used[c] = False
                p[i] = -1
    rec(0)
    return out


def canon(A):
    """Canonical form (bytes) of a graph: least adjacency bit string over the labellings compatible with colour refinement
    and individualisation (complete: backtracking over all choices in the first non-trivial cell)."""
    n = len(A)
    best = [None]

    def rec(col):
        col = refine(A, col)
        cells = {}
        for i, c in enumerate(col.tolist()):
            cells.setdefault(c, []).append(i)
        nontriv = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not nontriv:
            perm = np.argsort(col, kind="stable")
            B = A[np.ix_(perm, perm)]
            key = np.packbits(B[np.triu_indices(n, 1)]).tobytes()
            if best[0] is None or key < best[0]:
                best[0] = key
            return
        c = nontriv[0]
        for v in cells[c]:
            new = col * 2
            new[v] += 1
            rec(new)
    rec(None)
    return best[0]


def iso_map(A, B):
    """A permutation p with B[p[i], p[j]] = A[i, j], or None."""
    n = len(A)
    ca, cb = refine(A), refine(B)
    if sorted(ca.tolist()) != sorted(cb.tolist()):
        return None
    order = sorted(range(n), key=lambda i: (np.sum(ca == ca[i]), ca[i], i))
    p = [-1] * n
    used = [False] * n

    def rec(k):
        if k == n:
            return True
        i = order[k]
        for c in range(n):
            if used[c] or cb[c] != ca[i]:
                continue
            if all(A[i, order[kk]] == B[c, p[order[kk]]] for kk in range(k)):
                p[i] = c
                used[c] = True
                if rec(k + 1):
                    return True
                used[c] = False
                p[i] = -1
        return False
    return list(p) if rec(0) else None


# ----------------------------------------------------------------------------- matching of configurations
def kabsch_match(X, Y, allow_reflection=True, ntry=None):
    """Best relabelling and orthogonal map of Y onto X by anchoring ordered pairs: returns (dmax_gram, perm) with
    perm[i] = index in Y matched to point i of X, minimising max |G_X - G_Y[perm][:, perm]| heuristically
    (frames from ordered pairs of points, assignment by nearest neighbour / Hungarian)."""
    from scipy.optimize import linear_sum_assignment
    n = len(X)
    GX = X @ X.T
    best = (np.inf, None)

    def frame(P, a, b, sign):
        e1 = P[a]
        e2 = P[b] - (P[b] @ e1) * e1
        nr = np.linalg.norm(e2)
        if nr < 1e-9:
            return None
        e2 /= nr
        e3 = sign * np.cross(e1, e2)
        return np.array([e1, e2, e3])
    FX = frame(X, 0, 1, 1.0)
    CX = X @ FX.T
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            for sign in ((1.0, -1.0) if allow_reflection else (1.0,)):
                FY = frame(Y, a, b, sign)
                if FY is None:
                    continue
                CY = Y @ FY.T
                cost = ((CX[:, None, :] - CY[None, :, :]) ** 2).sum(-1)
                r, c = linear_sum_assignment(cost)
                GY = Y[c] @ Y[c].T
                d = np.abs(GX - GY).max()
                if d < best[0]:
                    best = (d, c.copy())
    return best


def gram_dist(X, Y, perm=None):
    GX = X @ X.T
    Yp = Y if perm is None else Y[perm]
    return float(np.abs(GX - Yp @ Yp.T).max())


# ----------------------------------------------------------------------------- minimisation in product cells
def cell_min(lo, hi, starts, maxiter=400, n=N, verbose=False):
    """Least energy over configurations with lo[i,j] <= x_i.x_j <= hi[i,j] (SLSQP from the given starts; an upper
    estimate of the true minimum; returns (E, X) or (inf, None) if no feasible point was found)."""
    iu = np.triu_indices(n, 1)
    lo_v, hi_v = lo[iu], hi[iu]

    def fun(x):
        return energy_grad_flat(x, n)

    def cons(x):
        X = x.reshape(n, 3)
        Xn = X / np.linalg.norm(X, axis=1, keepdims=True)
        g = (Xn @ Xn.T)[iu]
        return np.concatenate([g - lo_v, hi_v - g])

    def cons_jac(x):
        X = x.reshape(n, 3)
        nr = np.linalg.norm(X, axis=1, keepdims=True)
        Xn = X / nr
        m = len(iu[0])
        J = np.zeros((m, n, 3))
        I, Jx = iu
        g = (Xn @ Xn.T)[iu]
        # d(xi.xj)/dxi = (xj - (xi.xj) xi)/|Xi|
        J[np.arange(m), I] = (Xn[Jx] - g[:, None] * Xn[I]) / nr[I]
        J[np.arange(m), Jx] = (Xn[I] - g[:, None] * Xn[Jx]) / nr[Jx]
        J = J.reshape(m, 3 * n)
        return np.vstack([J, -J])
    best = (np.inf, None)
    for X0 in starts:
        try:
            r = minimize(fun, X0.ravel(), jac=True, method="SLSQP", constraints=[dict(type="ineq", fun=cons, jac=cons_jac)],
                         options=dict(maxiter=maxiter, ftol=1e-12))
        except Exception as e:           # noqa
            continue
        X = normalize(r.x.reshape(n, 3))
        viol = -min(cons(X.ravel()).min(), 0.0)
        if viol < 1e-7 and r.fun < best[0]:
            best = (float(energy(X)), X)
        if verbose:
            print("   start:", r.status, r.fun - ESTAR, viol)
    return best
