"""Find short sums of squares in the Legendre addition formula on a full graph.
The search uses collocation. All resulting matrices and the continuum of
pair arguments must subsequently pass the integer verifier.
"""

import os

for name in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[name] = "1"
import gzip, sys, time, argparse, concurrent.futures
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import legvander
import scipy.sparse as sp
import clarabel as cl

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "solve"))
from tight import intervals

U = 92.911655303
I, J = np.triu_indices(16, 1)
packed = J * (J + 1) // 2 + I
diag = np.arange(16) * (np.arange(16) + 3) // 2
lower = np.tril_indices(16)


def pair_grid(key, points):
    bounds = np.array(list(dict(intervals(key)).values()), float)
    assert bounds.shape == (120, 2)
    return np.linspace(*bounds.T, points).T


def model(key, d, points):
    g = pair_grid(key, points)
    B = legvander(g, d)[:, :, 1:]
    nr = g.size
    nc = 120 + 136 * d
    M = sp.coo_matrix(
        (
            np.concatenate([-np.ones(nr), np.sqrt(2) * B.ravel()]),
            (
                np.r_[np.arange(nr), np.repeat(np.arange(nr), d)],
                np.r_[
                    np.repeat(np.arange(120), points),
                    (120 + np.repeat(packed, points)[:, None] + 136 * np.arange(d)).ravel(),
                ],
            ),
        ),
        (nr, nc),
    )
    A = sp.vstack((M, -sp.eye(nc, format="csr")[120:]), format="csc")
    b = np.r_[(2 - 2 * g.ravel()) ** -0.5, np.zeros(136 * d)]
    c = np.r_[np.ones(120), np.zeros(136 * d)]
    c[(120 + diag[:, None] + 136 * np.arange(d)).ravel()] = 1
    return (
        sp.csc_matrix((nc, nc)),
        c,
        A,
        b,
        [cl.NonnegativeConeT(nr)] + [cl.PSDTriangleConeT(16) for _ in range(d)],
    )


def factors(v):
    x = np.array(v[120:]).reshape(-1, 136)
    m = np.zeros((len(x), 16, 16))
    m[:, lower[0], lower[1]] = x / np.sqrt(2)
    m = m + m.transpose(0, 2, 1)
    m[:, np.arange(16), np.arange(16)] = x[:, diag]
    w, q = np.linalg.eigh(m)
    return (q * np.sqrt(np.maximum(w, 0))[:, None, :])[:, :, ::-1].transpose(0, 2, 1)


def solve(key, d, n):
    cfg = cl.DefaultSettings()
    cfg.verbose = False
    cfg.max_threads = 1
    cfg.tol_gap_abs = 1.0e-5
    cfg.tol_gap_rel = 1.0e-7
    cfg.tol_feas = 1.0e-7
    solver = cl.DefaultSolver(*model(key, d, n), cfg)
    res = solver.solve()
    return factors(res.x), -res.obj_val - U


def chunk(task):
    keys, out, d, n = task
    start = time.monotonic()
    keys_done = []
    V = []
    B = []
    for k in keys:
        v, b = solve(k, d, n)
        V.append(v)
        B.append(b)
        keys_done.append(k)
    with open(str(out) + ".part", "wb") as f:
        np.savez(f, keys=keys_done, V=V, B=B)
    Path(str(out) + ".part").replace(out)
    return out.name, len(keys), np.count_nonzero(np.array(B) > 0.006), time.monotonic() - start


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("out", type=Path)
    arg.add_argument("--keys", type=Path, default=here.parent / "results/unlisted.txt.gz")
    arg.add_argument("--degree", type=int, default=5)
    arg.add_argument("--points", type=int, default=19)
    arg.add_argument("--workers", type=int, default=1)
    opt = arg.parse_args()
    opt.out.mkdir(exist_ok=True, parents=True)
    with gzip.open(opt.keys, "rt") if opt.keys.suffix == ".gz" else opt.keys.open() as f:
        keys = f.read().split()
    tasks = []
    for i in range(0, len(keys), 64):
        out = opt.out / f"{i:06}.npz"
        if out.exists():
            with np.load(out) as f:
                assert list(f["keys"]) == keys[i : i + 64] and f["V"].shape[1] == opt.degree
            continue
        tasks.append((keys[i : i + 64], out, opt.degree, opt.points))
    total = num = 0
    start = time.monotonic()
    with concurrent.futures.ProcessPoolExecutor(max_workers=opt.workers) as pool:
        for path, n, b, t in pool.map(chunk, tasks):
            total += n
            num += b
            print(path, n, b, round(t, 1), total, num, round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    main()
