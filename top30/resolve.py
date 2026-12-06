"""Excluding solves of the enumeration whose solution was NOT kept: solve them again, keep the solution, certify.

    ENUM16_THETA=3/10 ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol python resolve.py OUTDIR [MAXN=16] [GIB=110]
                                                                                    (run it from src/ on the server)

The solutions of excluding solves are kept since 29 November 2026, 20:38 (enum16solve.py, ENUM16_SOLDIR); the excluding
solves on record before that have none, and an exact certificate is made from the solution.  This program takes every
(pattern, degree) at the threshold of ENUM16_THETA that rec/enum16/solves.jsonl records as excluded and for which no
solution file exists, lowest number of labelled points first, and for each:

  1. solves the same program again in this process (enum16solve.solve, the very function of the enumeration; the
     solution is written to the folder of ENUM16_SOLDIR by that function if the solve excludes the pattern);
  2. appends the record to OUTDIR/resolve.jsonl -- NOT to rec/enum16/solves.jsonl, which belongs to the running
     enumeration; the record is the same kind of dictionary;
  3. if it excludes: certificate from the solution (exact/mkcert.py --sol ... --refine 0) and exact check against
     E~ (exact/check16.py), files as certall.py writes them (OUTDIR/theta-.../D<D>/<n>/<key>.cert.json.gz, .report.json);
  4. if the new solve does NOT exclude, or the certificate is not accepted: a line in OUTDIR/FAILED.txt.  Such a
     pattern was counted as excluded by the enumeration on the strength of a solve that cannot be reproduced.

One process, one solve at a time, at nice 19 (start it with nice); before each solve it waits while the processes of
the account together hold more than GIB - 3 GiB.  A solve with 9 labelled points at degree 6 holds 1.4 GB.  After MAXRUN
solves (environment, default 40) the process ends with status 3, so that a wrapper can start a fresh one:
    while :; do python resolve.py ...; [ $? = 3 ] || break; done
The file OUTDIR/STOP.resolve ends it after the running solve.  Floating point except for what the checker prints.
"""
import json
import os
import re
import subprocess
import sys
import time

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
ROOT = os.path.expanduser("~/Extrapolation/N16")
assert os.environ.get("ENUM16_SOLDIR"), "set ENUM16_SOLDIR (the folder of the kept solutions)"
sys.path.insert(0, os.path.join(ROOT, "src"))
import enum16solve as es  # noqa: E402

out = os.path.abspath(sys.argv[1])
maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 16
lim = int(sys.argv[3]) if len(sys.argv) > 3 else 110
UP = "92911655303/1000000000"
SOL = os.environ["ENUM16_SOLDIR"]
th = es.THETA.replace("/", "_")
os.makedirs(out, exist_ok=True)
log = lambda *x: print(time.strftime("%m-%d %H:%M:%S"), *x, flush=True)


def mine():
    p = subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "rss="], capture_output=True, text=True)
    return sum(int(x) for x in p.stdout.split()) / 1048576.0


recs = {}
with open(os.path.join(ROOT, "rec", "enum16", "solves.jsonl")) as f:
    for line in f:
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("theta") != es.THETA or r.get("st") != "X" or r.get("n", 99) > maxn:
            continue
        recs.setdefault((r["key"], r["D"]), r)
done = set()
if os.path.exists(os.path.join(out, "resolve.jsonl")):
    for line in open(os.path.join(out, "resolve.jsonl")):
        try:
            r = json.loads(line)
            done.add((r["key"], r["D"]))
        except Exception:
            pass
todo = [r for k, r in recs.items() if not os.path.exists(os.path.join(SOL, es.sol_path(r["key"], r["D"], int(r.get("zonal", 12))))) and k not in done]
todo.sort(key=lambda r: (r["n"], r["D"], r["key"]))
byn = {}
for r in todo:
    byn[(r["n"], r["D"])] = byn.get((r["n"], r["D"]), 0) + 1
log(f"theta {es.THETA}: {len(recs)} excluded (pattern, degree) on record; {len(todo)} without a kept solution to solve again: "
    + ", ".join(f"{n} points D{D}: {c}" for (n, D), c in sorted(byn.items())))
py = sys.executable
n_ok = n_bad = 0
maxrun = int(os.environ.get("MAXRUN", "40"))          # solves per process: the wrapper starts a new one (exit status 3)
for r in todo:
    if n_ok + n_bad >= maxrun:
        log(f"{maxrun} solves in this process: ending with status 3 for a fresh one")
        sys.exit(3)
    if os.path.exists(os.path.join(out, "STOP.resolve")):
        log("file STOP.resolve: ending")
        break
    while mine() > lim - 3:
        time.sleep(30)
    key, D, n, zonal = r["key"], r["D"], r["n"], int(r.get("zonal", 12))
    new = es.solve((key, D, zonal, float(r.get("tol", 1e-8)), "resolve"))
    new["old_safe"], new["old_status"] = r.get("safe"), r.get("status")
    good, why = False, ""
    if new.get("st") == "X" and new.get("sol"):
        d = os.path.join(out, f"theta-{th}", f"D{D}", str(n))
        os.makedirs(d, exist_ok=True)
        certf, repf, cfgf = os.path.join(d, key + ".cert.json.gz"), os.path.join(d, key + ".report.json"), os.path.join(d, key + ".cfg.json")
        json.dump(es.make_cfg(key, D, zonal), open(cfgf, "w"))
        p = subprocess.run([py, "-B", "mkcert.py", cfgf, certf, "--sol", os.path.join(SOL, new["sol"]), "--refine", "0"],
                           cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
        if p.returncode == 0 and os.path.exists(certf):
            open(repf, "w").close()
            q = subprocess.run([py, "-B", "check16.py", certf, "--upper", UP, "--target", UP, "--plain", "--cfg", cfgf, "--report", repf],
                               cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
            m1 = re.search(r"B - target >= (-?[0-9.]+(?:e[-+]?\d+)?)", q.stdout)
            good = q.returncode == 0 and "PROVED" in q.stdout
            new["margin"] = float(m1.group(1)) if m1 else None
            why = "" if good else "the checker did not accept the certificate"
        else:
            why = "no certificate was written: " + p.stderr[-200:]
        for x in (cfgf, certf + ".mk.json"):
            if os.path.exists(x):
                os.remove(x)
    else:
        why = f"the new solve does not exclude: status {new.get('status')}, corrected bound {new.get('safe')}"
    new["certified"] = good
    open(os.path.join(out, "resolve.jsonl"), "a").write(json.dumps(new, default=float) + "\n")
    if good:
        n_ok += 1
    else:
        n_bad += 1
        open(os.path.join(out, "FAILED.txt"), "a").write(f"{key} D{D} n{n} RESOLVE: {why}; old corrected bound {r.get('safe')} ({r.get('status')})\n")
        log(f"NOT CERTIFIED: {key} D{D} n{n}: {why}")
    if (n_ok + n_bad) % 100 == 0:
        log(f"{n_ok} solved again and certified, {n_bad} not; now at {n} labelled points")
log(f"done: {n_ok} solved again and certified, {n_bad} NOT; of {len(todo)}")
