"""Does the sampler of the breadth-first patterns find the patterns that real solves leave alive?  (calibration of 3.5)

Input: the extension pilots of ext16.py (configuration files PREFIX-*.json with their oracle file and the records of the
solves) and the key file of bfskeys16.py.  For every extension that the bound does not exclude, the program prints the
least energy found in its cell, the bound, and the lowest level g at which the sampler met the graph of its labelled
points (as an induced graph on the first k points of some breadth-first chain).

usage: calib16.py KEYS.json CFGDIR RECDIR PREFIX [PREFIX ...]
Floating point, sampling; evidence only.
"""
import sys, json, os, glob
import numpy as np
import bfs16


def graph_of(cfg):
    k = len(cfg["class_sizes"]) - 1
    A = np.zeros((k, k), bool)
    for a in range(k):
        for b in range(a + 1, k):
            A[a, b] = A[b, a] = cfg["pair_bounds"][f"{a},{b}"][0] != "-1"
    return A


if __name__ == "__main__":
    keys = json.load(open(sys.argv[1]))["results"]
    cfgdir, recdir = sys.argv[2], sys.argv[3]
    levels = sorted(keys, key=float)
    tot = {}
    for prefix in sys.argv[4:]:
        orc = json.load(open(os.path.join(cfgdir, prefix + "-oracle.json")))
        print(f"{prefix}:")
        for name in sorted(orc):
            o = orc[name]
            r = None
            for suf in ("-r.json", ".json"):
                p = os.path.join(recdir, name + suf)
                if os.path.exists(p) and os.path.getsize(p) > 0:
                    try:
                        r = json.load(open(p))
                    except Exception:
                        r = None
                    break
            if r is None or r["safe_minus_ref"] > 1e-4:
                continue
            cfg = json.load(open(os.path.join(cfgdir, name + ".json")))
            A = graph_of(cfg)
            k = len(A)
            key = bfs16.gkey(A, [0] * k)
            found = [lv for lv in levels if key in set(keys[lv]["graphs"][str(k)])]
            oe = o["oracle"]
            cls = "none" if oe is None else ("low" if oe <= 0.08 else "high")
            tot.setdefault(cls, []).append(bool(found))
            print(f"  {name}: {k} labelled, least energy found " + (f"{oe:+.4f}" if oe is not None else "none   ")
                  + f", bound {r['safe_minus_ref']:+.4f}; met by the sampler at the levels: " + (", ".join(found) if found else "never"))
    for cls, v in tot.items():
        print(f"not excluded, least energy {cls}: {len(v)} patterns, {sum(v)} met by the sampler")
