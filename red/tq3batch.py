"""The hybrid bound (tq3.py) on many patterns of the enumeration.  Floating point with sampled conditions; a survey.

    python tq3batch.py THETA KEYS OUT.jsonl K D [procs=8] [limit=N] [rounds=10] [seed=1] [blas=1]

KEYS: states-L<k>.jsonl or cands-L<k>.jsonl of a run (distinct pattern keys k2; of a cands file the kept ones), or a text
file with one key per line.  Keys that OUT has are skipped.  One JSON line per pattern: key, b, safe (corrected value
minus E*; -9 if the pattern was kept by an early decision), status, rounds, steps, rows, nvar, secs.
"""
import json
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
OPT = dict(procs=8, limit=0, rounds=10, seed=1, blas=1)
ARGS = []
for a in sys.argv[1:]:
    if "=" in a and a.split("=")[0] in OPT:
        k, v = a.split("=")
        OPT[k] = int(v)
    else:
        ARGS.append(a)
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = str(OPT["blas"])
os.environ.setdefault("RAYON_NUM_THREADS", "1")


def work(task):
    key, theta, K, d = task
    import tq
    import tq3
    import tqb
    t0 = time.time()
    out = dict(key=key, n=int(key.split(".")[0]), theta=theta, K=K, d=d, model="hybrid")
    try:
        sizes, iv = tq.cell_of_key(key, float(Fraction(theta)))
        m = tq3.TQ3(sizes, iv, K=K, d=d, L=16, dh=6)
        r = tqb.run(m, rounds=OPT["rounds"], stop_above=2e-3, stop_below=-3e-3, margin=1e-3)
        safe = r["safe"] if r["safe"] > -1e9 else -9.0
        out.update(b=r["b"], safe=safe, status=r["status"], rounds=r["rounds"], rows=r.get("rows", 0), nvar=r.get("nvar", 0), steps=r.get("steps", 0),
                   hist=[(h["why"], round(h["val"], 6), round(h.get("val_after", h["val"]), 6), h["steps"]) for h in r.get("hist", [])])
    except Exception as ex:                                             # noqa
        out.update(b=float("nan"), safe=-9.0, status="ERROR:" + repr(ex)[:200], rounds=0)
    out["secs"] = round(time.time() - t0, 1)
    out["date"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    return out


if __name__ == "__main__":
    theta, src, dst, K, d = ARGS[0], ARGS[1], ARGS[2], int(ARGS[3]), int(ARGS[4])
    keys = []
    for line in open(src):
        line = line.strip()
        if not line:
            continue
        if line.startswith("{"):
            r = json.loads(line)
            if r.get("st", "A") == "A":
                keys.append(r["k2"])
        else:
            keys.append(line.split()[0])
    keys = list(dict.fromkeys(keys))
    done = set()
    if os.path.exists(dst):
        for line in open(dst):
            try:
                done.add(json.loads(line)["key"])
            except Exception:                                           # noqa
                pass
    keys = [k for k in keys if k not in done]
    random.Random(OPT["seed"]).shuffle(keys)
    if OPT["limit"]:
        keys = keys[:OPT["limit"]]
    print(f"{len(keys)} patterns to do, {len(done)} done before", flush=True)
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(OPT["procs"], maxtasksperchild=4) as pool, open(dst, "a") as f:
        for i, rec in enumerate(pool.imap_unordered(work, [(k, theta, K, d) for k in keys])):
            f.write(json.dumps(rec) + "\n")
            f.flush()
            print(f"{i + 1}/{len(keys)} {rec['key']} b {rec['b']:+.5f} safe {rec['safe']:+.5f} {rec['status'][:16]} rounds {rec['rounds']} {rec['secs']} s", flush=True)
    print("finished", flush=True)
