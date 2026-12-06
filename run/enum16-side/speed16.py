"""Time of one solve of the enumeration with another linear solver of Clarabel, or with several threads.

    python speed16.py KEY D METHOD THREADS [zonal=12] [tol=1e-8] [SETTING=VALUE ...]

KEY: a pattern key of enum16.py (the contact threshold is read from ENUM16_THETA as in enum16solve.py).
METHOD: auto | qdldl | faer | mkl | ... (the setting direct_solve_method of Clarabel).  THREADS: max_threads of Clarabel.
Prints one JSON line.  Floating point; a timing, not a certificate.
"""
import json
import os
import sys
import time

key, D, method, threads = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
rest = sys.argv[5:]
extra = tuple(a for a in rest if "=" in a)
rest = [a for a in rest if "=" not in a]
zonal = int(rest[0]) if rest else 12
tol = float(rest[1]) if len(rest) > 1 else 1e-8
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
os.environ["RAYON_NUM_THREADS"] = str(threads)

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "enum16.py"))]
import enum16solve as es  # noqa: E402
import tb2  # noqa: E402
import tbx  # noqa: E402
import tby  # noqa: E402


def _solve(m, threads_=1, tol_=1e-9, max_iter=200, verbose=False):
    return tb2.solve(m, threads, tol_, max_iter, method, verbose, (f"time_limit={es.TIME_LIMIT}",) + extra)


tbx.solve_clarabel = _solve
t0 = time.time()
rec, m, sol = tby.run(es.make_cfg(key, D, zonal), "clarabel", threads, tol, 200)
st, note = es.classify(rec["status"], rec["safe_minus_ref"], rec["primal_minus_ref"])
print(json.dumps(dict(key=key, D=D, zonal=zonal, theta=es.THETA, method=method, threads=threads, extra=list(extra), status=rec["status"],
                      it=rec["iterations"], b=rec["minus_ref"], safe=rec["safe_minus_ref"], st=st, build_s=round(rec["build_s"], 1),
                      solve_s=round(rec["solve_s"], 1), eqs=rec["equations"], psd=rec["psd_scalar"], rss_mb=rec["maxrss_mb"],
                      wall_s=round(time.time() - t0, 1), date=time.strftime("%Y-%m-%dT%H:%M:%S"))), flush=True)
