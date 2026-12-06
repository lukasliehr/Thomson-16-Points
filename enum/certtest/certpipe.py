"""End-to-end test: a pattern of the enumeration -> solve (enum16solve.solve, the solution of an excluding solve is kept)
-> certificate from the kept solution (N16/exact/mkcert.py --sol) -> exact check (N16/exact/check16.py).

    ENUM16_THETA=3/10 python certpipe.py OUTDIR KEY D [REFINE=4] [BITS=60]

Everything is written to OUTDIR (sol/, cfg/, cert/, one JSON line per run in certpipe.jsonl).  The programs of N16/exact
are used as they are.  What counts is the last step: check16.py computes a bound B in exact arithmetic from the
certificate file and compares it with the upper bound of the least energy; "PROVED" means B > 92911655303/10^9.
"""
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.expanduser("~/Extrapolation/N16")
out = os.path.abspath(sys.argv[1])
key, D = sys.argv[2], int(sys.argv[3])
refine = sys.argv[4] if len(sys.argv) > 4 else "4"
bits = sys.argv[5] if len(sys.argv) > 5 else "60"
for d in ("sol", "cfg", "cert"):
    os.makedirs(os.path.join(out, d), exist_ok=True)
os.environ["ENUM16_SOLDIR"] = os.path.join(out, "sol")
sys.path[:0] = [HERE, os.path.join(ROOT, "src")]
import enum16solve as es                                    # noqa: E402

UP = "92911655303/1000000000"
rec = dict(key=key, D=D, theta=es.THETA, refine=refine, bits=bits)
solf = os.path.join(out, "sol", es.sol_path(key, D, 12))
t0 = time.time()
if not os.path.exists(solf):
    r = es.solve((key, D, 12, 1e-8, "certpipe"))
    rec.update(solve={k: r.get(k) for k in ("status", "b", "safe", "st", "note", "wall_s", "rss_mb", "sol", "sol_bytes", "sol_error")})
    if r["st"] != "X" or "sol" not in r:
        print(json.dumps(rec)); sys.exit(1)
rec["sol_bytes"] = os.path.getsize(solf)
cfg = es.make_cfg(key, D, 12)
cfgf = os.path.join(out, "cfg", f"{key}.D{D}.json")
json.dump(cfg, open(cfgf, "w"))
certf = os.path.join(out, "cert", f"{key}.D{D}.r{refine}.b{bits}.cert.json.gz")
py = sys.executable
t1 = time.time()
p = subprocess.run([py, "-B", "mkcert.py", cfgf, certf, "--sol", solf, "--refine", refine, "--bits", bits],
                   cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
t2 = time.time()
rec.update(mkcert_rc=p.returncode, mkcert_s=round(t2 - t1, 1), mkcert_err=p.stderr[-600:], cert_bytes=os.path.getsize(certf) if os.path.exists(certf) else 0)
if p.returncode == 0:
    q = subprocess.run([py, "-B", "check16.py", certf, "--upper", UP, "--target", UP, "--cfg", cfgf],
                       cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
    t3 = time.time()
    rec.update(check_rc=q.returncode, check_s=round(t3 - t2, 1), check_out=q.stdout[-900:], check_err=q.stderr[-300:])
print(json.dumps(rec))
open(os.path.join(out, "certpipe.jsonl"), "a").write(json.dumps(rec) + "\n")
