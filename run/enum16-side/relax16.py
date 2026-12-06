"""Experiment: one solve for all extensions of a state.

    python relax16.py STATES.jsonl OUT.jsonl [limit=40] [procs=8] [D=4] [seed=0] [mode=root]

For a kept state (pattern P, current point v) every extension adds a point w in contact with v and with a set S of the other
open points.  The *root cell* leaves the pairs of w with the open points other than v undetermined ([-1, 19/25]); it
contains the cells of all extensions of the state.  If the bound excludes the root cell, every extension is excluded by
that one certificate.  mode=root: the root cell.  mode=split: also, for every open point u != v, the two cells
"w in contact with u" and "w not in contact with u" (one level of branching).
STATES.jsonl: a file states-L<k>.jsonl of enum16run.py (field k4), or lines "pattern state ...".
One JSON line per cell.  Floating point; an experiment, not a certificate.
"""
import json
import os
import random
import sys
import time

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "enum16.py"))]
import enum16 as e  # noqa: E402
import enum16solve as es  # noqa: E402
from enum16est import state_of_key  # noqa: E402

N = 16


def cfg_relaxed(st, D, zonal, plus=(), minus=()):
    """Cell of the state with a new point w: in contact with v and with `plus`, not in contact with the closed points and
    with `minus`, undetermined to the other open points."""
    n, adj, cl, v, root = st
    TH, TOP = es.THETA, es.TOP
    pb = {}
    for a in range(n):
        for b in range(a + 1, n):
            pb[f"{a},{b}"] = [TH, TOP] if (adj[a] >> b) & 1 else ["-1", TH]
    w = n
    for a in range(n):
        if a == v or a in plus:
            pb[f"{a},{w}"] = [TH, TOP]
        elif (cl >> a) & 1 or a in minus:
            pb[f"{a},{w}"] = ["-1", TH]
        else:
            pb[f"{a},{w}"] = ["-1", TOP]
    nfree = N - n - 1
    if nfree >= 1:
        F = n + 1
        for a in range(n):
            pb[f"{a},{F}"] = ["-1", TH if (cl >> a) & 1 else TOP]
        pb[f"{w},{F}"] = ["-1", TOP]
        if nfree >= 2:
            pb[f"{F},{F}"] = ["-1", TOP]
    sizes = [1] * (n + 1) + ([nfree] if nfree else [])
    return dict(N=N, name="relaxed", D=D, class_sizes=sizes, pair_bounds=pb, box_products=False, reference=es.ESTAR, zonal=zonal,
                minor_deg=max(zonal, D), meta=dict(theta=TH, top=TOP))


def work(task):
    k4, D, plus, minus, tag = task
    st = state_of_key(k4)
    n, adj, cl, v, root = st
    t0 = time.time()
    out = dict(k4=k4, n=n + 1, D=D, tag=tag, plus=list(plus), minus=list(minus), theta=es.THETA,
               open=[u for u in range(n) if not (cl >> u) & 1 and u != v])
    try:
        import tb2
        import tbx
        import tby

        def _solve(m, threads=1, tol_=1e-9, max_iter=200, verbose=False):
            return tb2.solve(m, threads, tol_, max_iter, "auto", verbose, (f"time_limit={es.TIME_LIMIT}",))
        tbx.solve_clarabel = _solve
        rec, m, sol = tby.run(cfg_relaxed(st, D, 12, plus, minus), "clarabel", 1, 1e-8, 200)
        out.update(status=rec["status"], it=rec["iterations"], b=rec["minus_ref"], safe=rec["safe_minus_ref"], primal=rec["primal_minus_ref"],
                   build_s=rec["build_s"], solve_s=rec["solve_s"], eqs=rec["equations"], rss_mb=rec["maxrss_mb"])
        out["st"], out["note"] = es.classify(out["status"], out["safe"], out["primal"])
    except Exception as ex:                                             # noqa
        out.update(status="ERROR:" + repr(ex)[:300], st="A", note="err", b=float("nan"), safe=float("-inf"), solve_s=0.0, build_s=0.0)
    out["wall_s"] = round(time.time() - t0, 1)
    return out


if __name__ == "__main__":
    src, dst = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    D = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    mode = sys.argv[7] if len(sys.argv) > 7 else "root"
    keys = []
    for l in open(src):
        l = l.strip()
        if not l:
            continue
        keys.append(json.loads(l)["k4"] if l.startswith("{") else l.split()[1])
    keys = sorted(set(keys))
    keys = [k for k in keys if state_of_key(k)[3] >= 0]
    if limit and limit < len(keys):
        keys = random.Random(seed).sample(keys, limit)
    tasks = []
    for k4 in keys:
        tasks.append((k4, D, (), (), "root"))
        if mode == "split":
            n, adj, cl, v, root = state_of_key(k4)
            for u in range(n):
                if u != v and not (cl >> u) & 1:
                    tasks.append((k4, D, (u,), (), "plus"))
                    tasks.append((k4, D, (), (u,), "minus"))
    try:
        os.nice(19)
    except Exception:                                                   # noqa
        pass
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(procs, initializer=es.init_worker, maxtasksperchild=8) as pool, open(dst, "a") as f:
        for r in pool.imap_unordered(work, tasks):
            f.write(json.dumps(r) + "\n")
            f.flush()
    print(f"{len(tasks)} cells of {len(keys)} states", flush=True)
