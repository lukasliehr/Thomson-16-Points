"""Experiment: are the candidates that the bound excludes on their own cell already excluded on a sub-pattern with one or
two points fewer?  (The driver skips the chain members with n - 1 and n - 2 points, option --gap-big.)

    python gaptest.py THINREC LEVEL OUT.jsonl [limit=40] [procs=6] [D=4] [seed=0]

THINREC: record folder of a thinned run; candidates of LEVEL that were excluded by their own solve (cands-L<k>.jsonl) are
rebuilt from the live kept states of LEVEL - 1; for a sample of them the sub-patterns on the n - 1 and the n - 2 points
nearest to the new point are solved.  Floating point; an experiment, not a certificate.
"""
import json
import os
import random
import sys

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "enum16.py"))]
import enum16 as e  # noqa: E402
import enum16solve as es  # noqa: E402
from enum16est import state_of_key  # noqa: E402

if __name__ == "__main__":
    rec, L, dst = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    D = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    seed = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    excl = {}
    for l in open(os.path.join(rec, f"cands-L{L:02d}.jsonl")):
        r = json.loads(l)
        if r["st"] == "X" and r["how"] == "solve" and r["kind"] == "ext":
            excl[r["k2"]] = None
    for l in open(os.path.join(rec, f"states-L{L - 1:02d}.jsonl")):
        st = state_of_key(json.loads(l)["k4"])
        if st[3] < 0:
            continue
        n = st[0]
        for S in e.ext_sets(st):
            k4, cst, order = e.canon_state(e.extend_state(st, S), True)
            k2 = e.pkey(cst[0], cst[1], cst[2])
            if k2 in excl and excl[k2] is None:
                excl[k2] = (cst, order.index(n))
    found = sorted(k for k, v in excl.items() if v is not None)
    print(f"{len(excl)} candidates excluded by their own solve, {len(found)} rebuilt", flush=True)
    pick = found if limit >= len(found) else random.Random(seed).sample(found, limit)
    tasks, info = [], {}
    for k2 in pick:
        (n, adj, cl, v, root), f = excl[k2]
        order = e.near_order(n, adj, cl, f)
        for m in (n - 2, n - 1):
            sk = e.pkey(*e.sub(n, adj, cl, order[:m]))
            info[sk] = (k2, m)
            tasks.append((sk, D, 12, 1e-8, f"gap{n - m}"))
    try:
        os.nice(19)
    except Exception:                                                   # noqa
        pass
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(procs, initializer=es.init_worker, maxtasksperchild=8) as pool, open(dst, "a") as fo:
        for r in pool.imap_unordered(es.solve, tasks):
            r["of"], r["m"] = info[r["key"]]
            fo.write(json.dumps(r) + "\n")
            fo.flush()
    print(f"{len(tasks)} solves for {len(pick)} candidates", flush=True)
