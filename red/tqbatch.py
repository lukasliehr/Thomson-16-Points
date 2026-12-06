"""The sampled three-point bound of high degree (tq.py) on many patterns of the enumeration.  Floating point; a survey.

    python tqbatch.py THETA KEYS OUT.jsonl K L DH GROUPS [procs=3] [limit=N] [rounds=8] [ng=4] [ngw=4] [nrand=3000] [maxadd=100]

KEYS: a file states-L<k>.jsonl or cands-L<k>.jsonl of a run (the distinct pattern keys `k2` are taken; of a cands file
only the kept ones, st "A"), or a text file with one key per line.  Keys that OUT already has are skipped.  One line
of JSON per pattern: key, n, b and safe (bound and corrected bound minus E*), status, rounds, rows, nvar, secs.
Solver: the barrier method of tqb.py with its early decisions (excluded: safe > 0.001; status Barrier:below or
Barrier:low: not excluded, safe is then -9).
"""
import json
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

OPT = dict(procs=3, limit=0, rounds=10, ng=4, ngw=4.0, nrand=3000, maxadd=150, seed=1)
ARGS = []
for a in sys.argv[1:]:
    if "=" in a and a.split("=")[0] in OPT:
        k, v = a.split("=")
        OPT[k] = float(v) if k == "ngw" else int(v)
    else:
        ARGS.append(a)


def groups_of(mode, sizes):
    nc = len(sizes)
    if mode == "typed":
        return list(range(nc))
    if mode == "blind":
        return [0] * nc
    if mode == "lf":
        return [0 if s == 1 else 1 for s in sizes] if any(s > 1 for s in sizes) else [0] * nc
    raise SystemExit("GROUPS: typed, blind or lf")


def work(task):
    key, theta, K, L, dh, gm = task
    import tq
    t0 = time.time()
    out = dict(key=key, n=int(key.split(".")[0]), theta=theta, K=K, L=L, dh=dh, groups=gm)
    try:
        sizes, iv = tq.cell_of_key(key, float(Fraction(theta)))
        import tqb
        m = tq.TQ(sizes, iv, K=K, L=L, dh=dh, groups=groups_of(gm, sizes))
        r = tqb.run(m, rounds=OPT["rounds"], ng=OPT["ng"], ngw=OPT["ngw"], nrand=OPT["nrand"], maxadd=OPT["maxadd"],
                    stop_above=2e-3, stop_below=-3e-3, margin=1e-3)
        safe = r["safe"] if r["safe"] > -1e9 else -9.0
        out.update(b=r["b"], safe=safe, status=r["status"], rounds=r["rounds"], rows=r.get("rows", 0), nvar=r.get("nvar", 0), steps=r.get("steps", 0),
                   hist=[(h["why"], round(h["val"], 6), round(h.get("val_after", h["val"]), 6), h["steps"]) for h in r.get("hist", [])])
    except Exception as ex:                                             # noqa
        out.update(b=float("nan"), safe=float("-inf"), status="ERROR:" + repr(ex)[:200], rounds=0)
    out["secs"] = round(time.time() - t0, 1)
    out["date"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    return out


if __name__ == "__main__":
    theta, src, dst = ARGS[0], ARGS[1], ARGS[2]
    K, L, dh, gm = int(ARGS[3]), int(ARGS[4]), int(ARGS[5]), ARGS[6]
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
    ctx = mp.get_context("spawn")
    with ctx.Pool(OPT["procs"], maxtasksperchild=8) as pool, open(dst, "a") as f:
        for i, rec in enumerate(pool.imap_unordered(work, [(k, theta, K, L, dh, gm) for k in keys])):
            f.write(json.dumps(rec) + "\n")
            f.flush()
            print(f"{i + 1}/{len(keys)} {rec['key']} b {rec['b']:+.5f} safe {rec['safe']:+.5f} {rec['status'][:14]} rounds {rec['rounds']} {rec['secs']} s", flush=True)
    print("finished", flush=True)
