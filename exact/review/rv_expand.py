#!/usr/bin/env python3
"""Reviewer's test 8 (exact): classes of several points against classes of one point.

    python3 rv_expand.py CERT [CERT ...]          the given certificates
    python3 rv_expand.py random [SEEDS=60]        random certificates of rv_random.py

A certificate with classes of sizes n_a is rewritten as a certificate in which every point is a class of its own
("expansion"): the pair type of two points gets the data of the pair type of their classes, the share of a third point
is the share of its class, a rooted block of a point is the block of its class with one row per (other point, degree)
copied from the row of (class of that point, degree), a row of a two-point factor is the row of the class, and the
sums of squares of a triple of points are those of its triple type.  By the proof of Theorem 1 both certificates state
the same cell and the same inequality, term by term, so the checker must return EXACTLY the same rational number B for
both - but for the expanded one it never uses a class size other than 1 (all multiplicities are 0 or 1).  A difference
would be an error in the counting of classes (m_c, N_T, N_ab, n_a r_a, the trace of the two-point terms, R_aa).
"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402


def expand(obj):
    sizes = obj["class_sizes"]
    cls = [a for a, n in enumerate(sizes) for _ in range(n)]
    N = len(cls)
    edge = lambda a, b: (a, b) if a <= b else (b, a)
    pr = {(p["a"], p["b"]): p for p in obj["pairs"]}
    out = {"format": obj["format"], "name": str(obj.get("name")) + " (expanded)", "N": N, "class_sizes": [1] * N,
           "pairs": [], "roots": [], "zonal": [], "triples": []}
    for p in range(N):
        for q in range(p + 1, N):
            src = pr[edge(cls[p], cls[q])]
            rec = {"a": p, "b": q, "lo": src["lo"], "hi": src["hi"], "s0": src["s0"], "s1": src["s1"]}
            if "extra" in src:
                rec["extra"] = list(src["extra"])
            sh = {}
            for r in range(N):
                if r != p and r != q and str(cls[r]) in src.get("shares", {}):
                    sh[str(r)] = src["shares"][str(cls[r])]
            rec["shares"] = sh
            rec["minor"] = src.get("minor", {})
            out["pairs"].append(rec)
    for r in obj.get("roots", []):
        a, k = r["a"], r["k"]
        rows = r["Y"]["m"]
        for p in range(N):
            if cls[p] != a:
                continue
            feats, m = [], []
            for f, row in zip(r["feats"], rows):
                if f == ["g"]:
                    feats.append(["g"])
                    m.append(row)
                else:
                    for q in range(N):
                        if q != p and cls[q] == f[0]:
                            feats.append([q, f[1]])
                            m.append(row)
            out["roots"].append({"a": p, "k": k, "feats": feats, "Y": {"e": r["Y"]["e"], "m": m}})
    for z in obj.get("zonal", []):
        out["zonal"].append({"n": z["n"], "V": {"e": z["V"]["e"], "m": [z["V"]["m"][cls[p]] for p in range(N)]}})
    sos = {tuple(t["t"]): t["blocks"] for t in obj.get("triples", [])}
    for tri in itertools.combinations(range(N), 3):
        T = tuple(cls[p] for p in tri)                    # the points are numbered class by class, so T is sorted
        if T in sos:
            out["triples"].append({"t": list(tri), "blocks": sos[T]})
    return out


def compare(obj, label):
    r1 = check16.verify(check16.Cert(obj))
    ex = expand(obj)
    r2 = check16.verify(check16.Cert(ex))
    keys = ("bound", "triple_sum", "root_sum", "zonal_sum", "minor_sum", "triple_l1")
    same = all(check16.as_fraction(r1[k]) == check16.as_fraction(r2[k]) for k in keys)
    print(f"{label}: classes {obj['class_sizes']}: B = {float(check16.as_fraction(r1['bound'])):.12e}; expanded to {len(ex['class_sizes'])} classes of one point: "
          f"B = {float(check16.as_fraction(r2['bound'])):.12e}; all six numbers exactly equal: {same}  {'ok' if same else 'FAILED'}", flush=True)
    return same, ex


def main():
    bad = 0
    if len(sys.argv) > 1 and sys.argv[1] == "random":
        import rv_random
        n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
        done = 0
        for seed in range(n):
            obj = rv_random.random_cert(seed)
            if max(obj["class_sizes"]) == 1:
                continue
            done += 1
            bad += not compare(obj, f"random seed {seed}")[0]
        print(f"{done - bad} of {done} random certificates with classes of several points: expansion gives exactly the same numbers")
    else:
        for path in sys.argv[1:]:
            same, ex = compare(rv_lib.load_json(path), os.path.basename(path))
            bad += not same
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
