#!/usr/bin/env python3
"""Reviewer's test 4: look for a configuration of a cell whose value lies BELOW the certified bound (a soundness bug if found).

    python3 rv_search.py CERT [--cfg CFG] [--starts 20] [--seed 1] [--init FILE.json[:KEY]] [--spread 0.3] [--out FILE]

The cell is read from the certificate (and, with --cfg, compared with the configuration file here, independently of
check16.compare_cfg).  The exact bound B is computed with check16.py.  Starts: with --init, perturbations of the given
configuration (spread: standard deviation of the perturbation, drawn between 0 and the given number) and the configuration
itself; otherwise random points.  From every start the value  sum_pairs f + extra  is minimized over the cell by an
augmented Lagrangian (rv_opt.py); the result counts only if every inner product lies inside its interval (the optimizer
works with intervals shrunk by 1e-9, and the margin to the true ends is printed).

Prints one line per start and at the end the least value found in the cell and its distance to B.
"""
import argparse
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import rv_opt                                                                 # noqa: E402
import check16                                                                # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--cfg", default=None)
    ap.add_argument("--starts", type=int, default=20)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--init", default=None)
    ap.add_argument("--spread", type=float, default=0.3)
    ap.add_argument("--out", default=None)
    ap.add_argument("--bound", default=None, help="skip the checker and use this bound (a fraction)")
    ap.add_argument("--feas", action="store_true", help="first move every start towards the cell (violation only)")
    ap.add_argument("--mu0", type=float, default=10.0)
    ap.add_argument("--relabel", action="store_true", help="with --init: apply a random permutation of the points to every start")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    t0 = time.time()
    obj = rv_lib.load_json(a.cert)
    cell = rv_opt.cell_from_cert(obj)
    if a.cfg:
        cfg = json.load(open(a.cfg))
        c2 = rv_opt.cell_from_cfg(cfg, with_extra=False)
        assert cfg["class_sizes"] == obj["class_sizes"], "class sizes differ"
        pb = {tuple(sorted(int(q) for q in k.split(","))): v for k, v in cfg["pair_bounds"].items()}
        for rec in obj["pairs"]:
            lo, hi = pb.pop((rec["a"], rec["b"]))
            assert Fraction(lo) == Fraction(rec["lo"]) and Fraction(hi) == Fraction(rec["hi"]), "intervals differ"
        assert not pb, "pair types differ"
        assert c2.lo0 == cell.lo0 and c2.hi0 == cell.hi0
    if a.bound:
        B = Fraction(a.bound)
    else:
        B = check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])
    Bf = float(B)
    print(f"{a.cert}: {cell.N} points, classes {obj['class_sizes']}; certified B = {Bf:.12f}   [{time.time() - t0:.1f} s]", flush=True)
    X0 = None
    if a.init:
        path, _, key = a.init.partition(":")
        X0 = json.load(open(path))
        if key:
            X0 = X0[key]
    best = None
    nin = 0
    vals = []
    for s in range(a.starts):
        if X0 is None:
            Xs = rv_opt.random_points(cell.N, rng)
        else:
            sd = 0.0 if s == 0 and not a.relabel else rng.uniform(0.0, a.spread)
            Xs = rv_lib.normalize([[v + rng.gauss(0, sd) for v in p] for p in X0])
            if a.relabel:
                rng.shuffle(Xs)
        if a.feas:
            Xs = cell.feasible_start(Xs)
        X, v, marg, en, viol = cell.solve(Xs, mu0=a.mu0)
        inside = marg >= 0.0
        nin += inside
        flag = ""
        if inside:
            vals.append(v)
            if best is None or v < best[0]:
                best = (v, marg, en, [list(p) for p in X])
            if v < Bf:
                flag = "   <<<<<< BELOW THE CERTIFIED BOUND"
        print(f"  start {s}: value {v:.12f}, energy {en:.12f}, margin {marg:+.2e}, in the cell: {inside}, value - B = {v - Bf:+.6e}{flag}   [{time.time() - t0:.0f} s]",
              flush=True)
    if best is None:
        print(f"RESULT {os.path.basename(a.cert)}: no start ended inside the cell ({a.starts} starts)")
    else:
        print(f"RESULT {os.path.basename(a.cert)}: {nin} of {a.starts} starts ended inside the cell; least value {best[0]:.12f} "
              f"(energy {best[2]:.12f}, margin {best[1]:.2e}); least value - B = {best[0] - Bf:+.6e}  "
              f"{'ok: no configuration below the bound found' if best[0] >= Bf else 'SOUNDNESS BUG: A CONFIGURATION OF THE CELL LIES BELOW THE BOUND'}")
        if a.out:
            json.dump(dict(cert=a.cert, bound=str(B), value=best[0], energy=best[2], margin=best[1], X=best[3], values=sorted(vals)),
                      open(a.out, "w"))


if __name__ == "__main__":
    main()
