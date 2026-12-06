"""One cell with every point a class of its own, without symmetry: the typed bound of tby.py (degree D, two-point terms
`zonal`) as enum16solve.py runs it, for a configuration file of gcell.py.  Floating point; nothing is a certificate.

    python runcell.py CFG.json [threads=1] [tol=1e-8] > record.json            (run it from src/)

With the environment variable TOP30_SOLDIR the solver's solution is kept there when the cell is excluded (as
enum16solve.py does for the enumeration: an exact certificate is made from it without solving again).
"""
import json
import os
import sys
import time

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
cfgf = sys.argv[1]
nthr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
tol = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-8
os.environ["RAYON_NUM_THREADS"] = str(nthr)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import enum16solve as es  # noqa: E402
import tb2  # noqa: E402
import tbx  # noqa: E402
import tby  # noqa: E402

cfg = json.load(open(cfgf))


def _solve(m, threads_=1, tol_=1e-9, max_iter=200, verbose=False):
    return tb2.solve(m, nthr, tol_, max_iter, "auto", verbose, (f"time_limit={6 * 3600.0}",))


tbx.solve_clarabel = _solve
t0 = time.time()
rec, m, sol = tby.run(cfg, "clarabel", 1, tol, 200)
st, note = es.classify(rec["status"], rec["safe_minus_ref"], rec["primal_minus_ref"])
out = dict(name=cfg.get("name"), D=cfg["D"], zonal=cfg.get("zonal", 0), threads=nthr, tol=tol, status=rec["status"], iterations=rec["iterations"],
           minus_ref=rec["minus_ref"], safe_minus_ref=rec["safe_minus_ref"], primal_minus_ref=rec["primal_minus_ref"], st=st, note=note,
           build_s=round(rec["build_s"], 1), solve_s=round(rec["solve_s"], 1), equations=rec["equations"], psd_scalar=rec["psd_scalar"],
           maxrss_mb=rec["maxrss_mb"], wall_s=round(time.time() - t0, 1), meta=cfg.get("meta"), date=time.strftime("%Y-%m-%dT%H:%M:%S"))
sd = os.environ.get("TOP30_SOLDIR", "")
if sd and sol is not None and st == "X":
    import numpy as np
    os.makedirs(sd, exist_ok=True)
    f = os.path.join(sd, cfg.get("name", "cell") + ".npz")
    np.savez_compressed(f, vfree=sol["vfree"], vpsd=sol["vpsd"])
    out["sol"] = f
json.dump(out, sys.stdout, indent=1, default=float)
