"""Sample test of the exact step on the enumeration's own excluding solves (1 December 2026).

    ENUM16_THETA=3/10 python certsample.py OUTDIR PER_GROUP [SEED=1] [GIB=100]         (run it from src/ on the server)

Reads rec/enum16/solves.jsonl, takes the solves at the threshold of ENUM16_THETA that exclude their pattern and whose
solution was kept (N16/sol, written by enum16solve.py), groups them by (degree, labelled points, note of the solve:
ok | num | inf) and draws PER_GROUP of each group at random.  For each of them: the cell as enum16solve.make_cfg gives
it, a certificate from the kept solution without a new solve and without the repair (exact/mkcert.py --sol ...
--refine 0), and the exact check against E~ = 92911655303/10^9 (exact/check16.py; "PROVED" means that the certified
bound exceeds E~).  One JSON line per solve in OUTDIR/certsample.jsonl and a table at the end.  The certificates are
deleted after their check (KEEP=1 in the environment keeps them).  One process at a time; before each creation the
script waits until the processes of the account together hold at most GIB - 3 GiB.

What it measures: whether an exclusion of the enumeration, accepted there when the solver's corrected bound exceeds
E* by more than 10^-4, turns into an exact certificate; how much is lost; time and memory.  The programs of N16/exact
are used as they are.  What the checker prints is the result; the rest is floating point.
"""
import json
import os
import random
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
per = int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
lim = int(sys.argv[4]) if len(sys.argv) > 4 else 100
keep = os.environ.get("KEEP", "") == "1"
UP = "92911655303/1000000000"
SOL = os.path.join(ROOT, "sol")
for d in ("cfg", "cert"):
    os.makedirs(os.path.join(out, d), exist_ok=True)


def mine():
    p = subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "rss="], capture_output=True, text=True)
    return sum(int(x) for x in p.stdout.split()) / 1048576.0


groups, seen = {}, set()
with open(os.path.join(ROOT, "rec", "enum16", "solves.jsonl")) as f:
    for line in f:
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("theta") != es.THETA or r.get("st") != "X" or not r.get("sol"):
            continue
        k = (r["key"], r["D"])
        if k in seen or not os.path.exists(os.path.join(SOL, r["sol"])):
            continue
        seen.add(k)
        groups.setdefault((r["D"], r["n"], r.get("note")), []).append(r)
rng = random.Random(seed)
todo = []
for g in sorted(groups):
    lst = sorted(groups[g], key=lambda r: r["key"])
    rng.shuffle(lst)
    todo += [(g, r) for r in lst[:per]]
print(f"theta {es.THETA}: {len(seen)} excluding solves with a kept solution in {len(groups)} groups; {len(todo)} drawn (seed {seed})", flush=True)
for g in sorted(groups):
    print(f"   degree {g[0]}, {g[1]:2d} labelled points, note {g[2]}: {len(groups[g])}", flush=True)
py = sys.executable
res = []
for g, r in todo:
    while mine() > lim - 3:
        time.sleep(30)
    key, D = r["key"], r["D"]
    cfgf = os.path.join(out, "cfg", f"{key}.D{D}.json")
    certf = os.path.join(out, "cert", f"{key}.D{D}.cert.json.gz")
    json.dump(es.make_cfg(key, D, int(r.get("zonal", 12))), open(cfgf, "w"))
    rec = dict(key=key, D=D, n=r["n"], note=r.get("note"), status=r.get("status"), safe=r.get("safe"), b=r.get("b"))
    t0 = time.time()
    p = subprocess.run(["/usr/bin/time", "-f", "MAXRSS_KB %M", "nice", "-n", "19", py, "-B", "mkcert.py", cfgf, certf, "--sol",
                        os.path.join(SOL, r["sol"]), "--refine", "0"], cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
    t1 = time.time()
    mm = re.search(r"MAXRSS_KB (\d+)", p.stderr)
    rec.update(mkcert_rc=p.returncode, mkcert_s=round(t1 - t0, 1), mkcert_gb=round(int(mm.group(1)) / 1048576.0, 2) if mm else None,
               cert_bytes=os.path.getsize(certf) if os.path.exists(certf) else 0)
    if p.returncode != 0:
        rec["mkcert_err"] = p.stderr[-400:]
    else:
        q = subprocess.run(["nice", "-n", "19", py, "-B", "check16.py", certf, "--upper", UP, "--target", UP, "--cfg", cfgf],
                           cwd=os.path.join(ROOT, "exact"), capture_output=True, text=True)
        m1 = re.search(r"B - target >= (-?[0-9.]+(?:e[-+]?\d+)?)", q.stdout)
        rec.update(check_rc=q.returncode, check_s=round(time.time() - t1, 1), proved="PROVED" in q.stdout,
                   margin=float(m1.group(1)) if m1 else None)
        if q.returncode != 0:
            rec["check_tail"] = (q.stdout[-500:] + q.stderr[-200:])
        if not keep and os.path.exists(certf):
            os.remove(certf)
    res.append((g, rec))
    open(os.path.join(out, "certsample.jsonl"), "a").write(json.dumps(rec) + "\n")
    print(f"{key} D{D} n{r['n']} {r.get('note')}: safe {r.get('safe')}, mkcert rc {rec['mkcert_rc']} {rec['mkcert_s']} s {rec['mkcert_gb']} GB, "
          f"proved {rec.get('proved')}, certified margin {rec.get('margin')}", flush=True)
print("\ngroup (degree, points, note): drawn, proved, smallest certified margin, largest loss against the corrected bound, time, memory")
for g in sorted(groups):
    rs = [x for gg, x in res if gg == g]
    if not rs:
        continue
    ok = [x for x in rs if x.get("proved")]
    ms = [x["margin"] for x in ok if x.get("margin") is not None]
    loss = [x["safe"] - x["margin"] for x in ok if x.get("margin") is not None and isinstance(x.get("safe"), float) and abs(x["safe"]) < 1e6]
    print(f"   {g}: {len(rs)}, {len(ok)}, {min(ms) if ms else None}, {max(loss) if loss else None}, "
          f"{max(x['mkcert_s'] for x in rs)} s, {max((x['mkcert_gb'] or 0) for x in rs)} GB")
