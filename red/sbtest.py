"""Strong branching: how many children does a kept state have for each choice of its current point?  (floating point)

    python sbtest.py STATES.jsonl OUT.json [m=24] [procs=36] [seed=1] [d6=1]

The chain of the enumeration extends the "current" point, which a fixed rule picks (breadth first).  Any rule that is
a function of the state gives a valid chain, so the current point could be chosen per state.  For m sampled kept
states of a level and EVERY labelled point v that is not closed, the children are decided with the typed bound of the
enumeration: the extensions by a new point in contact with v and a subset of the other open points, and the state with
v closed.  A child is excluded if a sub-pattern has an excluding solve on record (cover), or by its own solve of degree
4, or (d6=1) of degree 6; a closing with fewer neighbours than the first point is dropped as in the driver.
Printed: for every state the number of kept children per choice of v, the choice of the driver marked with *.
Solves on record are used; new ones are written to OUT.solves.jsonl.
"""
import itertools
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
os.environ["ENUM16_THETA"] = "3/10"
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[_v] = "1"
import enum16 as e  # noqa: E402
import enum16solve as es  # noqa: E402

OPT = dict(m=24, procs=36, seed=1, d6=1)
ARGS = []
for a in sys.argv[1:]:
    if "=" in a:
        k, v = a.split("=")
        OPT[k] = int(v)
    else:
        ARGS.append(a)
XSET = None


def state_of(k4):
    n, adj, cols = e.from_key(k4)
    closed = sum(1 << i for i, c in enumerate(cols) if c & 1)
    v = next((i for i, c in enumerate(cols) if c & 2), -1)
    root = next(i for i, c in enumerate(cols) if c & 4)
    return (n, tuple(adj), closed, v, root)


def load(paths):
    R = {}
    for p in paths:
        if not os.path.exists(p):
            continue
        for line in open(p):
            try:
                r = json.loads(line)
            except Exception:                                           # noqa
                continue
            if r.get("theta", "2/5") != "3/10" or "st" not in r or r.get("zonal", 12) != 12 or r.get("D") not in (4, 6):
                continue
            R[(r["key"], r["D"])] = r["st"]
    return R


def covered(n, adj, closed):
    """A sub-pattern (any set of at least 3 vertices; its closed points, or a part of them) with an excluding solve on record."""
    for size in range(3, n + 1):
        for U in itertools.combinations(range(n), size):
            m, a2, c2 = e.sub(n, adj, closed, list(U))
            cb = list(e.bits(c2))
            for r in range(len(cb), -1, -1):
                for C in itertools.combinations(cb, r):
                    if e.pkey(m, a2, sum(1 << x for x in C)) in XSET:
                        return True
    return False


def children(task):
    """(index, v) -> list of (kind, pattern key or None, why) for the children of the state with the current point v."""
    idx, st, v = task
    n, adj, closed, v0, root = st
    st2 = (n, adj, closed, v, root)
    out = []
    for S in e.ext_sets(st2):
        c = e.extend_state(st2, S)
        if any(e.popcount(a) > 8 for a in c[1]):
            out.append(("ext", None, "deg9"))
            continue
        key = e.pkey(c[0], c[1], c[2])
        out.append(("ext", key, "cover" if covered(c[0], list(c[1]), c[2]) else "open"))
    c2 = closed | (1 << v)
    rootclosed = (closed >> root) & 1 or v == root
    if rootclosed and v != root and e.popcount(adj[v]) < e.popcount(adj[root]):
        out.append(("close", None, "wlog"))
    else:
        key = e.pkey(n, list(adj), c2)
        out.append(("close", key, "cover" if covered(n, list(adj), c2) else "open"))
    return idx, v, out


def init(xs):
    global XSET
    XSET = xs
    es.init_worker()


if __name__ == "__main__":
    src, dst = ARGS[0], ARGS[1]
    own = dst + ".solves.jsonl"
    R = load([os.path.join(HERE, "..", "rec", "enum16", "solves.jsonl"), own])
    xs = {k for (k, D), st in R.items() if st == "X"}
    print(f"{len(R)} solves on record, {len(xs)} excluded patterns", flush=True)
    keys = [json.loads(x)["k4"] for x in open(src)]
    random.Random(OPT["seed"]).shuffle(keys)
    states = [state_of(k) for k in keys[:OPT["m"]]]
    tasks = []
    for i, st in enumerate(states):
        n, adj, closed, v0, root = st
        for v in range(n):
            if not (closed >> v) & 1:
                tasks.append((i, st, v))
    import multiprocessing as mp
    t0 = time.time()
    with mp.get_context("spawn").Pool(OPT["procs"], initializer=init, initargs=(xs,)) as pool:
        res = pool.map(children, tasks, chunksize=1)
        print(f"children of {len(tasks)} (state, point) pairs listed, {time.time() - t0:.0f} s", flush=True)
        for D in ((4, 6) if OPT["d6"] else (4,)):
            need = set()
            for idx, v, ch in res:
                for kind, key, why in ch:
                    if why != "open":
                        continue
                    if D == 4 and (key, 4) not in R:
                        need.add(key)
                    if D == 6 and R.get((key, 4)) == "A" and (key, 6) not in R:
                        need.add(key)
            need = sorted(need, key=lambda k: int(k.split(".")[0]))
            print(f"degree {D}: {len(need)} solves", flush=True)
            with open(own, "a") as f:
                for j, r in enumerate(pool.imap_unordered(es.solve, [(k, D, 12, 1e-9, "sb") for k in need])):
                    R[(r["key"], D)] = r["st"]
                    f.write(json.dumps(r) + "\n")
                    f.flush()
                    if (j + 1) % 50 == 0:
                        print(f"   {j + 1}/{len(need)} done, {time.time() - t0:.0f} s", flush=True)
    table = {}
    for idx, v, ch in res:
        kept = 0
        cnt = dict(cover=0, x4=0, x6=0, kept=0, other=0)
        for kind, key, why in ch:
            if why in ("deg9", "wlog"):
                cnt["other"] += 1
            elif why == "cover":
                cnt["cover"] += 1
            elif R.get((key, 4)) == "X":
                cnt["x4"] += 1
            elif OPT["d6"] and R.get((key, 6)) == "X":
                cnt["x6"] += 1
            else:
                cnt["kept"] += 1
        table.setdefault(idx, {})[v] = cnt
    rows = []
    for i, st in enumerate(states):
        n, adj, closed, v0, root = st
        ks = {v: c["kept"] for v, c in table[i].items()}
        best = min(ks.values())
        rows.append(dict(state=keys[i], v0=v0, kept=ks, driver=ks.get(v0), best=best, detail=table[i]))
        print(f"{keys[i]}: kept children per current point " + " ".join(f"{v}{'*' if v == v0 else ''}:{k}" for v, k in sorted(ks.items())) + f"   driver {ks.get(v0)}, best {best}")
    drv = [r["driver"] for r in rows if r["driver"] is not None]
    bst = [r["best"] for r in rows if r["driver"] is not None]
    print(f"{len(drv)} states: kept children with the driver's point: mean {sum(drv) / len(drv):.2f}; with the best point: mean {sum(bst) / len(bst):.2f}; "
          f"ratio {sum(drv) / max(1, sum(bst)):.2f}")
    json.dump(rows, open(dst, "w"))
