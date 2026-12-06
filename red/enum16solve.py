"""COPY of src/enum16solve.py for the reduction attack (red/): a degree D >= 100 means the sampled three-point bound
of degree D - 100 of red/tq.py (function solve_tq); everything else is unchanged.

One solve of the enumeration: the typed bound (tby.py: degree D, two-point terms up to degree `zonal`) on the cell of a
pattern given by its canonical key (enum16.py).  Used by enum16run.py in worker processes; also from the command line:

    python enum16solve.py KEY [D=4] [zonal=12] [tol=1e-9]

Floating point; the result is a number, not a proof.

Solutions of the excluding solves (environment variable ENUM16_SOLDIR=<folder>).  An exact certificate of an exclusion
is made from the solver's solution of this very program (N16/exact: mkcert.py --sol).  If the variable is set, the
solution (the free variables and the PSD variables, as tby.run returns them) of every solve that excludes its pattern
is written to <folder>/theta-<a>_<b>/D<D>-z<zonal>/<n>/<key>.npz, and the record gets the fields `sol` (the path below
<folder>) and `sol_bytes`.  A failure to write is recorded (`sol_error`) and changes nothing else.  Not set: as before.
"""
import os
import sys
import time

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

N = 16
ESTAR = 92.911655302544943
THETA, TOP = os.environ.get("ENUM16_THETA", "2/5"), "19/25"     # contact threshold (a fraction, as text) and upper end of all intervals
MARGIN = 1e-4          # a pattern is excluded when the corrected bound exceeds E* by more than this
TIME_LIMIT = 3 * 3600.0
SOLDIR = os.environ.get("ENUM16_SOLDIR", "")                    # keep the solutions of the excluding solves there (see the head)


def sol_path(key, D, zonal, theta=None):
    """Path, below the folder of the solutions, of the solution of a solve."""
    th = (theta or THETA).replace("/", "_")
    return os.path.join(f"theta-{th}", f"D{D}-z{zonal}", key.split(".")[0], key + ".npz")


def make_cfg(key, D=4, zonal=12):
    import enum16 as e
    n, adj, closed = e.pat_of_key(key)
    pb = {}
    for a in range(n):
        for b in range(a + 1, n):
            pb[f"{a},{b}"] = [THETA, TOP] if (adj[a] >> b) & 1 else ["-1", THETA]
    if n < N:
        for a in range(n):
            pb[f"{a},{n}"] = ["-1", THETA if (closed >> a) & 1 else TOP]
        if N - n >= 2:
            pb[f"{n},{n}"] = ["-1", TOP]
    sizes = [1] * n + ([N - n] if n < N else [])
    return dict(N=N, name=key, D=D, class_sizes=sizes, pair_bounds=pb, box_products=False, reference=ESTAR, zonal=zonal,
                minor_deg=max(zonal, D), meta=dict(Estar=ESTAR, key=key, theta=THETA, top=TOP))


def classify(status, safe, primal=None, margin=MARGIN):
    """('X' excluded | 'A' not excluded, note).  The corrected bound decides; an unbounded value (the relaxation of the cell
    is infeasible) is an exclusion.  Notes: ok, inf (status primal infeasible), num (the solver stopped early)."""
    if "PrimalInfeasible" in status:
        return "X", "inf"
    if status.startswith("Solved"):
        return ("X" if safe > margin else "A"), "ok"
    if status.startswith("ERROR"):
        return "A", "err"
    if safe > margin:
        return "X", "num"
    return "A", "num"


TQ_MARGIN = 1e-3      # degree 100 + K: the sampled bound of tq.py excludes when its corrected value exceeds E* by more than this
TQ_OPT = dict(rounds=10, ng=4, ngw=4.0, nrand=3000, maxadd=150, stop_above=2e-3, stop_below=-3e-3, margin=TQ_MARGIN)


def solve_tq(task):
    """Degree D = 100 + K: the three-point bound of degree K with sampled conditions and kernels per class (red/tq.py),
    solved by the barrier method of red/tqb.py with early decisions.  Floating point with sampled conditions: `safe` is
    the value of an iterate that satisfies all sampled conditions, minus the violations found in a last random sample.
    A survey of what this bound would decide; not a certificate, and weaker evidence than a solve of tby.py."""
    key, D, zonal, tol, tag = task[:5]
    t0 = time.time()
    out = dict(key=key, D=D, zonal=zonal, tol=tol, tag=tag, n=int(key.split(".")[0]), theta=THETA)
    try:
        import resource
        from fractions import Fraction
        import tq
        import tqb
        sizes, iv = tq.cell_of_key(key, float(Fraction(THETA)), float(Fraction(TOP)))
        m = tq.TQ(sizes, iv, K=D - 100, L=16, dh=6)
        r = tqb.run(m, **TQ_OPT)
        if r["status"] == "EmptyType":
            r["b"] = r["safe"] = 9.0
        safe = r["safe"] if r["safe"] > -1e9 else -9.0
        out.update(status=r["status"] + "@tq", it=r.get("steps", 0), b=r["b"], safe=safe, primal=float("nan"), build_s=0.0,
                   solve_s=r["secs"], eqs=r.get("rows", 0), psd=r.get("nvar", 0),
                   rss_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, loss_id=0.0, rounds=r["rounds"],
                   hist=[(h["why"], round(h["val"], 6), round(h.get("val_after", h["val"]), 6), h["steps"]) for h in r.get("hist", [])])
    except Exception as ex:                                             # noqa
        out.update(status="ERROR:" + repr(ex)[:300], it=-1, b=float("nan"), safe=float("-inf"), primal=float("nan"),
                   build_s=0.0, solve_s=0.0, eqs=0, psd=0, rss_mb=0.0, loss_id=float("nan"))
    out["st"], out["note"] = ("X" if out["safe"] > TQ_MARGIN else "A"), "tq"
    out["wall_s"] = round(time.time() - t0, 2)
    out["pid"] = os.getpid()
    out["date"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    return out


def solve(task):
    """task = (key, D, zonal, tol, tag[, threads]) -> compact record (dict).  threads: threads of the linear algebra of the
    solver (the environment variable RAYON_NUM_THREADS of the process must not be smaller)."""
    key, D, zonal, tol, tag = task[:5]
    if D >= 100:
        return solve_tq(task)
    nthr = task[5] if len(task) > 5 else 1
    t0 = time.time()
    out = dict(key=key, D=D, zonal=zonal, tol=tol, tag=tag, n=int(key.split(".")[0]), theta=THETA)
    if nthr > 1:
        out["threads"] = nthr
    sol = None
    try:
        import tb2
        import tbx
        import tby

        def _solve_clarabel(m, threads=1, tol_=1e-9, max_iter=200, verbose=False):
            return tb2.solve(m, nthr, tol_, max_iter, "auto", verbose, (f"time_limit={TIME_LIMIT}",))
        tbx.solve_clarabel = _solve_clarabel
        rec, m, sol = tby.run(make_cfg(key, D, zonal), "clarabel", 1, tol, 200)
        out.update(status=rec["status"], it=rec["iterations"], b=rec["minus_ref"], safe=rec["safe_minus_ref"],
                   primal=rec["primal_minus_ref"], build_s=rec["build_s"], solve_s=rec["solve_s"], eqs=rec["equations"],
                   psd=rec["psd_scalar"], rss_mb=rec["maxrss_mb"], loss_id=rec["loss_identity"])
    except Exception as ex:                                             # noqa
        out.update(status="ERROR:" + repr(ex)[:300], it=-1, b=float("nan"), safe=float("-inf"), primal=float("nan"),
                   build_s=0.0, solve_s=0.0, eqs=0, psd=0, rss_mb=0.0, loss_id=float("nan"))
    out["st"], out["note"] = classify(out["status"], out["safe"], out["primal"])
    if SOLDIR and sol is not None and out["st"] == "X":
        try:
            import numpy as np
            rel = sol_path(key, D, zonal)
            f = os.path.join(SOLDIR, rel)
            os.makedirs(os.path.dirname(f), exist_ok=True)
            tmp = f[:-4] + f".tmp{os.getpid()}.npz"
            np.savez_compressed(tmp, vfree=sol["vfree"], vpsd=sol["vpsd"])
            os.replace(tmp, f)
            out["sol"], out["sol_bytes"] = rel, os.path.getsize(f)
        except Exception as ex:                                         # noqa
            out["sol_error"] = repr(ex)[:200]
    out["wall_s"] = round(time.time() - t0, 2)
    out["pid"] = os.getpid()
    out["date"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    return out


def init_worker():
    try:
        os.nice(0)
    except Exception:                                                   # noqa
        pass
    import numpy            # noqa: F401  (warm up the imports once per worker)
    import scipy.sparse     # noqa: F401
    import clarabel         # noqa: F401
    import tby              # noqa: F401


if __name__ == "__main__":
    import json
    key = sys.argv[1]
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    zonal = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    tol = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-9
    print(json.dumps(solve((key, D, zonal, tol, "cli"))))
