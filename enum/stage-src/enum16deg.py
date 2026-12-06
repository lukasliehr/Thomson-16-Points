"""Solve the cells of a list of patterns of the enumeration with another degree of the bound (comparison of degrees).
One JSON line per pattern (the record of enum16solve.solve).  Floating point; evidence only.

    python enum16deg.py KEYS.txt OUT.jsonl D [zonal=12] [procs=4] [limit=0] [seed=0] [threads=1]

KEYS.txt: one pattern key per line (further columns ignored).  limit > 0: a random sample of that many keys (seed).
Keys already in OUT.jsonl with the same D and zonal are skipped.  threads: threads of one solve (for solves whose
memory, not the number of cores, limits how many run at a time; measured gain 1.55 with 2 threads, 2.2 with 4).
With ENUM16_DEG_ORDER=file in the environment the keys are solved in the order of the file (the most wanted first)
instead of sorted.
"""
import json
import os
import random
import sys

import enum16solve as es

if __name__ == "__main__":
    src, out, D = sys.argv[1], sys.argv[2], int(sys.argv[3])
    zonal = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    limit = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    seed = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    threads = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    if threads > 1:                                         # the workers inherit the size of the thread pool
        os.environ["RAYON_NUM_THREADS"] = str(threads)
    keys = sorted({l.split()[0] for l in open(src) if l.strip()})
    if os.environ.get("ENUM16_DEG_ORDER") == "file":
        keys = list(dict.fromkeys(l.split()[0] for l in open(src) if l.strip()))
    if limit and limit < len(keys):
        keys = random.Random(seed).sample(sorted(keys), limit)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            try:
                r = json.loads(l)
            except Exception:                               # noqa
                continue
            if r.get("D") == D and r.get("zonal") == zonal:
                done.add(r["key"])
    tasks = [(k, D, zonal, 1e-8, f"deg{D}") + ((threads,) if threads > 1 else ()) for k in keys if k not in done]
    try:
        os.nice(19)
    except Exception:                                       # noqa
        pass
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(procs, initializer=es.init_worker, maxtasksperchild=4) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(es.solve, tasks):
            f.write(json.dumps(r) + "\n")
            f.flush()
    print(f"{len(tasks)} solved, {len(done)} were there", flush=True)
