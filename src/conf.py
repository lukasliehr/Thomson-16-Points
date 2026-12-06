"""Candidate configurations and landscape diagnostics (floating point, evidence only).

Energy E_s(X) = sum_{i<j} |x_i - x_j|^{-s} for N points on the unit sphere S^{d-1} of R^d.
  Thomson problem:        d = 3, s = 1
  harmonic energy on S^3: d = 4, s = 2

usage: conf.py D S NMIN NMAX STARTS OUTDIR [procs]
Writes OUTDIR/cand_d{D}_s{S}_N{N}.npz (best configuration, list of local minima) and prints one summary line per N.
"""
import sys, os, json, time
import numpy as np
from scipy.optimize import minimize


# ----------------------------------------------------------------------------- energy
def energy_grad(xflat, N, d, s):
    X = xflat.reshape(N, d)
    nrm = np.linalg.norm(X, axis=1, keepdims=True)
    Y = X / nrm
    D2 = 2.0 - 2.0 * (Y @ Y.T)
    np.fill_diagonal(D2, 1.0)
    D2 = np.maximum(D2, 1e-300)
    P = D2 ** (-0.5 * s)
    np.fill_diagonal(P, 0.0)
    E = 0.5 * P.sum()
    W = D2 ** (-0.5 * s - 1.0)
    np.fill_diagonal(W, 0.0)
    gY = s * (W @ Y)
    gX = (gY - np.sum(gY * Y, axis=1, keepdims=True) * Y) / nrm
    return E, gX.ravel()


def energy(Y, s):
    G = Y @ Y.T
    iu = np.triu_indices(len(Y), 1)
    return float(np.sum((2.0 - 2.0 * G[iu]) ** (-0.5 * s)))


def fder(t, s):
    """f(t) = (2-2t)^(-s/2) and its first two derivatives in t."""
    q = 2.0 - 2.0 * t
    f0 = q ** (-0.5 * s)
    f1 = s * q ** (-0.5 * s - 1.0)
    f2 = s * (s + 2.0) * q ** (-0.5 * s - 2.0)
    return f0, f1, f2


def tangent_basis(Y):
    """Orthonormal basis of the tangent space of (S^{d-1})^N at Y: array (N(d-1), N, d)."""
    N, d = Y.shape
    B = np.zeros((N * (d - 1), N, d))
    for i in range(N):
        # complete Y[i] to an orthonormal basis
        M = np.eye(d) - np.outer(Y[i], Y[i])
        U, S, _ = np.linalg.svd(M)
        B[i * (d - 1):(i + 1) * (d - 1), i, :] = U[:, :d - 1].T
    return B


def hessian(Y, s):
    """Riemannian Hessian of E on (S^{d-1})^N in the basis tangent_basis(Y), and the gradient there."""
    N, d = Y.shape
    G = Y @ Y.T
    B = tangent_basis(Y)
    m = B.shape[0]
    Bm = B.reshape(m, N * d)
    f0, f1, f2 = fder(np.where(np.eye(N, dtype=bool), 0.0, G), s)
    for a in (f1, f2):
        np.fill_diagonal(a, 0.0)
    # Euclidean Hessian blocks of E(Y) = sum_{i<j} f(y_i.y_j) as a function of unconstrained Y:
    #   d2E/dy_i dy_j = f2_ij y_j y_i^T + f1_ij I   (i != j),   d2E/dy_i dy_i = sum_j f2_ij y_j y_j^T
    H = np.zeros((N * d, N * d))
    for i in range(N):
        Hii = (Y.T * f2[i]) @ Y
        H[i * d:(i + 1) * d, i * d:(i + 1) * d] = Hii
        for j in range(N):
            if j != i:
                H[i * d:(i + 1) * d, j * d:(j + 1) * d] = f2[i, j] * np.outer(Y[j], Y[i]) + f1[i, j] * np.eye(d)
    gradE = (f1 @ Y)                                   # dE/dy_i = sum_j f1_ij y_j
    # curvature correction of the sphere: - (gradE_i . y_i) |v_i|^2
    lam = np.sum(gradE * Y, axis=1)
    Ht = Bm @ H @ Bm.T
    C = np.zeros(m)
    for i in range(N):
        C[i * (d - 1):(i + 1) * (d - 1)] = lam[i]
    Ht -= np.diag(C)
    gt = Bm @ gradE.ravel()
    return 0.5 * (Ht + Ht.T), gt, B


def newton_polish(Y, s, iters=30):
    Y = Y.copy()
    N, d = Y.shape
    for _ in range(iters):
        H, g, B = hessian(Y, s)
        if np.linalg.norm(g) < 1e-13:
            break
        w, V = np.linalg.eigh(H)
        keep = np.abs(w) > 1e-8 * max(1.0, np.abs(w).max())
        step = -(V[:, keep] / w[keep]) @ (V[:, keep].T @ g)
        Y = Y + np.tensordot(step, B, axes=(0, 0))
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    H, g, B = hessian(Y, s)
    return Y, float(np.linalg.norm(g)), np.linalg.eigvalsh(H)


# ----------------------------------------------------------------------------- symmetry
def sym_group(Y, tol=1e-7):
    """All orthogonal maps permuting the configuration, as permutations. Returns list of (perm, det)."""
    N, d = Y.shape
    G = Y @ Y.T
    # base: d points with well conditioned Gram
    base = [0]
    while len(base) < d:
        best, bi = -1.0, None
        for j in range(N):
            if j in base:
                continue
            sv = np.linalg.svd(Y[base + [j]], compute_uv=False)[-1]
            if sv > best:
                best, bi = sv, j
        base.append(bi)
    A = Y[base].T                                      # columns = base points
    Ainv = np.linalg.inv(A)
    out = []

    def rec(img):
        k = len(img)
        if k == d:
            Q = Y[img].T @ Ainv
            Z = Y @ Q.T
            # match rows of Z to rows of Y
            S = Z @ Y.T
            perm = np.argmax(S, axis=1)
            if np.all(S[np.arange(N), perm] > 1 - tol) and len(set(perm.tolist())) == N:
                out.append((perm.copy(), float(np.sign(np.linalg.det(Q)))))
            return
        for j in range(N):
            if j in img:
                continue
            if all(abs(G[j, img[a]] - G[base[k], base[a]]) < tol for a in range(k)):
                rec(img + [j])

    rec([])
    return out


def orbit_info(Y, tol=1e-7):
    grp = sym_group(Y, tol)
    N = len(Y)
    order = len(grp)
    nrot = sum(1 for p, dt in grp if dt > 0)
    orb = -np.ones(N, dtype=int)
    k = 0
    for i in range(N):
        if orb[i] < 0:
            for p, _ in grp:
                orb[p[i]] = k
            k += 1
    stab = np.array([sum(1 for p, _ in grp if p[i] == i) for i in range(N)])
    stabrot = np.array([sum(1 for p, dt in grp if p[i] == i and dt > 0) for i in range(N)])
    sizes = [int(np.sum(orb == j)) for j in range(k)]
    sto = [int(stab[np.where(orb == j)[0][0]]) for j in range(k)]
    stro = [int(stabrot[np.where(orb == j)[0][0]]) for j in range(k)]
    return dict(order=order, rot=nrot, orbit_sizes=sizes, stab=sto, stab_rot=stro, orbit=orb.tolist())


def distinct_ips(Y, tol=1e-6):
    G = Y @ Y.T
    v = np.sort(G[np.triu_indices(len(Y), 1)])
    vals, mult = [v[0]], [1]
    for x in v[1:]:
        if x - vals[-1] > tol:
            vals.append(x)
            mult.append(1)
        else:
            mult[-1] += 1
    return np.array(vals), np.array(mult)


# ----------------------------------------------------------------------------- search
def one_start(args):
    N, d, s, seed = args
    rng = np.random.default_rng(seed)
    x0 = rng.normal(size=N * d)
    r = minimize(energy_grad, x0, args=(N, d, s), jac=True, method="L-BFGS-B",
                 options=dict(maxiter=20000, maxfun=40000, ftol=1e-15, gtol=1e-10))
    Y = r.x.reshape(N, d)
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    return float(r.fun), Y


def search(N, d, s, starts, seed0=0, pool=None):
    jobs = [(N, d, s, seed0 + 1000003 * N + k) for k in range(starts)]
    res = pool.map(one_start, jobs, chunksize=max(1, starts // 64)) if pool else [one_start(j) for j in jobs]
    res.sort(key=lambda r: r[0])
    # cluster by energy
    mins = []
    for E, Y in res:
        if not mins or E - mins[-1][0] > 1e-7 * max(1.0, abs(E)):
            mins.append([E, Y, 1])
        else:
            mins[-1][2] += 1
    return mins


def analyse(N, d, s, starts, outdir, pool=None):
    t0 = time.time()
    mins = search(N, d, s, starts, pool=pool)
    polished = []
    for E, Y, cnt in mins[:6]:
        Yp, gn, ev = newton_polish(Y, s)
        polished.append((energy(Yp, s), Yp, cnt, gn, ev))
    polished.sort(key=lambda r: r[0])
    E, Y, cnt, gn, ev = polished[0]
    nz = d * (d - 1) // 2
    evs = np.sort(ev)
    info = orbit_info(Y)
    vals, mult = distinct_ips(Y)
    rec = dict(N=N, d=d, s=s, E=E, gradnorm=gn, hits=cnt, starts=starts,
               n_minima_seen=len(mins),
               second=(polished[1][0] - E) if len(polished) > 1 else None,
               second_index_ok=bool(len(polished) > 1 and np.sort(polished[1][4])[nz] > 1e-7) if len(polished) > 1 else None,
               hess_zero=evs[:nz].tolist(), hess_min=float(evs[nz]), hess_next=evs[nz:nz + 4].tolist(),
               group_order=info["order"], rot_order=info["rot"], orbit_sizes=info["orbit_sizes"],
               stab=info["stab"], stab_rot=info["stab_rot"],
               n_ip=int(len(vals)), ip_min=float(vals[0]), ip_max=float(vals[-1]),
               n_antipodal=int(mult[0]) if vals[0] < -1 + 1e-6 else 0, secs=time.time() - t0)
    np.savez(os.path.join(outdir, f"cand_d{d}_s{s:g}_N{N}.npz"), Y=Y, E=E,
             minE=np.array([p[0] for p in polished]), ips=vals, mult=mult, orbit=np.array(info["orbit"]),
             Y2=polished[1][1] if len(polished) > 1 else Y)
    json.dump(rec, open(os.path.join(outdir, f"cand_d{d}_s{s:g}_N{N}.json"), "w"))
    return rec


if __name__ == "__main__":
    d, s = int(sys.argv[1]), float(sys.argv[2])
    nmin, nmax, starts, outdir = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 8
    os.makedirs(outdir, exist_ok=True)
    import multiprocessing as mp
    with mp.Pool(procs) as pool:
        for N in range(nmin, nmax + 1):
            r = analyse(N, d, s, starts, outdir, pool)
            sec = "none" if r["second"] is None else f"{r['second']:.6f}"
            print(f"N={N:3d} E={r['E']:.12f} hits={r['hits']}/{starts} minima={r['n_minima_seen']} 2nd=+{sec} "
                  f"|G|={r['group_order']}(rot {r['rot_order']}) orbits={r['orbit_sizes']} stab={r['stab']} "
                  f"nip={r['n_ip']} ip=[{r['ip_min']:.5f},{r['ip_max']:.5f}] antip={r['n_antipodal']} "
                  f"hmin={r['hess_min']:.4f} grad={r['gradnorm']:.1e} t={r['secs']:.0f}s", flush=True)
