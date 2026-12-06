"""Exact certificates for ALL excluding solves of the enumeration whose solution was kept (1 December 2026).

    ENUM16_THETA=3/10 python certall.py OUTDIR [MAXN=16] [GIB=112]                     (run it from src/ on the server)

Reads rec/enum16/solves.jsonl and takes every solve at the threshold of ENUM16_THETA that excludes its pattern, has at
most MAXN labelled points and a kept solution (N16/sol, written by enum16solve.py); one per (pattern, degree), lowest
number of labelled points first.  For each: the cell as enum16solve.make_cfg gives it, a certificate from the kept
solution without a new solve and without the repair (exact/mkcert.py --sol ... --refine 0), and the exact check against
E~ = 92911655303/10^9 (exact/check16.py --target: "PROVED" means that the certified bound exceeds E~).

    OUTDIR/theta-<a>_<b>/D<D>/<n>/<key>.cert.json.gz      the certificate (kept)
    OUTDIR/theta-<a>_<b>/D<D>/<n>/<key>.report.json       the checker's report (the bound as a fraction)
    OUTDIR/certall.jsonl                                   one line per solve (appended)
    OUTDIR/FAILED.txt                                      the solves whose certificate was not made or not accepted

A solve whose report exists, says "target_proved" and was made with the checker's option --plain is skipped, so the
program can be stopped (file OUTDIR/STOP, or a signal) and started again, and run again later for the solves that the
enumeration has added.  A certificate with an older report is checked again without being remade; RECHECK=1 in the
environment checks every existing certificate again (the final pass with the final checker).  One process, one at a
time; before each creation it waits while the processes of the account together hold more than GIB - 1 GiB.  The
programs of N16/exact are used as they are.  What the checker prints is the result; the rest is floating point.

Why (review of the enumeration, REVIEW-enum.md, finding L2): an exclusion of a low level that failed its exact
certificate after the run would re-open every step that was dropped through it.  Made while the run goes on, the
certificates cost seconds each.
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
sys.path.insert(0, os.path.join(ROOT, "src"))
import enum16solve as es  # noqa: E402

out = os.path.abspath(sys.argv[1])
maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 16
lim = int(sys.argv[3]) if len(sys.argv) > 3 else 112
UP = "92911655303/1000000000"
SOL = os.path.join(ROOT, "sol")
th = es.THETA.replace("/", "_")
os.makedirs(out, exist_ok=True)
log = lambda *x: print(time.strftime("%m-%d %H:%M:%S"), *x, flush=True)


def mine():
    p = subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "rss="], capture_output=True, text=True)
    return sum(int(x) for x in p.stdout.split()) / 1048576.0


todo, seen, nosol = [], set(), 0
with open(os.path.join(ROOT, "rec", "enum16", "solves.jsonl")) as f:
    for line in f:
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("theta") != es.THETA or r.get("st") != "X" or r.get("n", 99) > maxn:
            continue
        k = (r["key"], r["D"])
        if k in seen:
            continue
        if not r.get("sol") or not os.path.exists(os.path.join(SOL, r["sol"])):
            nosol += 1
            continue
        seen.add(k)
        todo.append(r)
todo.sort(key=lambda r: (r["n"], r["D"], r["key"]))
log(f"theta {es.THETA}: {len(todo)} excluding solves with a kept solution and at most {maxn} labelled points; "
    f"{nosol} records of excluding solves without one (some of the same patterns)")
py = sys.executable
n_ok = n_skip = n_bad = 0
t_start = time.time()
for r in todo:
    if os.path.exists(os.path.join(out, "STOP")):
        log("file STOP: ending")
        break
    key, D, n = r["key"], r["D"], r["n"]
    d = os.path.join(out, f"theta-{th}", f"D{D}", str(n))
    certf, repf, cfgf = os.path.join(d, key + ".cert.json.gz"), os.path.join(d, key + ".report.json"), os.path.join(d, key + ".cfg.json")
    recheck = os.environ.get("RECHECK", "") == "1" and os.path.exists(certf)      # check the certificate file again, do not remake it
    if not recheck and os.path.exists(repf) and os.path.getsize(repf) > 0:
        try:
            rp = json.load(open(repf))
            if rp.get("target_proved") in (True, "True") and rp.get("plain") is True:
                n_skip += 1
                continue
            recheck = os.path.exists(certf)               # a report of the checker before --plain: check again
        except Exception:
            pass
    while mine() > lim - 1:
        time.sleep(30)
    os.makedirs(d, exist_ok=True)
    json.dump(es.make_cfg(key, D, int(r.get("zonal", 12))), open(cfgf, "w"))
    rec = dict(key=key, D=D, n=n, note=r.get("note"), status=r.get("status"), safe=r.get("safe"))
    t0 = time.time()
    if recheck:
        p = subprocess.CompletedProcess([], 0, "", "")
        rec["recheck"] = True
    else:
        p = subprocess.run(["nice", "-n", "19", py, "-B", "mkcert.py", cfgf, certf, "--sol", os.path.join(SOL, r["sol"]), "--refine", "0"],
                           cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
    rec.update(mkcert_rc=p.returncode, mkcert_s=round(time.time() - t0, 1))
    good = False
    if p.returncode == 0 and os.path.exists(certf):
        open(repf, "w").close()
        q = subprocess.run(["nice", "-n", "19", py, "-B", "check16.py", certf, "--upper", UP, "--target", UP, "--plain", "--cfg", cfgf, "--report", repf],
                           cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
        m1 = re.search(r"B - target >= (-?[0-9.]+(?:e[-+]?\d+)?)", q.stdout)
        good = q.returncode == 0 and "PROVED" in q.stdout
        rec.update(check_rc=q.returncode, proved=good, margin=float(m1.group(1)) if m1 else None, cert_bytes=os.path.getsize(certf))
        if not good:
            rec["check_tail"] = (q.stdout[-400:] + q.stderr[-200:])
    else:
        rec["mkcert_err"] = p.stderr[-400:]
    if os.path.exists(os.path.join(d, key + ".cert.json.gz.mk.json")):
        os.remove(os.path.join(d, key + ".cert.json.gz.mk.json"))
    os.remove(cfgf)
    open(os.path.join(out, "certall.jsonl"), "a").write(json.dumps(rec) + "\n")
    if good:
        n_ok += 1
    else:
        n_bad += 1
        open(os.path.join(out, "FAILED.txt"), "a").write(f"{key} D{D} n{n} note {r.get('note')} safe {r.get('safe')} mkcert_rc {rec['mkcert_rc']} proved {rec.get('proved')} margin {rec.get('margin')}\n")
        log(f"NOT CERTIFIED: {key} D{D} n{n}: safe {r.get('safe')}, margin {rec.get('margin')}")
    if (n_ok + n_bad) % 200 == 0:
        log(f"{n_ok} certified, {n_bad} not, {n_skip} had a report; now at {n} labelled points; {(time.time() - t_start) / max(1, n_ok + n_bad):.1f} s each")
log(f"done: {n_ok} certified in this run, {n_bad} NOT certified, {n_skip} had a report already; of {len(todo)}")
