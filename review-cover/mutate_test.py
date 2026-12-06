"""Differential test of top30/covercheck.py (first form) against the reviewer's exact subdivision.

Each trial changes 1 to 3 things in copies of the configuration files (the originals are not touched; the copies go to
review-cover/mut/): an interval end of a slab, of a torn cell or of the near cell is moved inwards (a hole may open) or
outwards, or a cell is left out, or a cell is replaced by its image under a relabelling that is not an automorphism.
Then
    V1 = verdict of covercheck.py on the changed list (run as a subprocess, exactly as in 10.10),
    V2 = truth, decided exactly by exact_cover.decide: the changed list covers W iff every removed part of a cell
         (intersected with W) is covered by the images of the changed cells (the unchanged list covers W: verified
         separately by exact_cover.py candidate).  A hole comes with a witness point, tested directly.
A soundness error of covercheck.py would be a trial with V1 = "COVER VERIFIED" and V2 = "not covered".

    python3 mutate_test.py SEED NTRIALS [--full K]      (--full K: the first K trials also run the full decision on W)
"""
import json
import os
import random
import subprocess
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec

HERE = os.path.dirname(os.path.abspath(__file__))
COVERCHECK = os.path.join(TOP30, "covercheck.py")


def write_cfg(src, dst, changes=None, newbox=None):
    c = json.load(open(src))
    if newbox is not None:
        lo, hi = newbox
        c["pair_bounds"] = {f"{a},{b}": [str(Fraction(lo[i], SCALE)), str(Fraction(hi[i], SCALE))] for i, (a, b) in enumerate(PAIRS)}
    for (i, side, val) in (changes or []):
        a, b = PAIRS[i]
        key = f"{a},{b}" if f"{a},{b}" in c["pair_bounds"] else f"{b},{a}"
        c["pair_bounds"][key][side] = str(Fraction(val, SCALE))
    json.dump(c, open(dst, "w"))


def main():
    seed, ntr = int(sys.argv[1]), int(sys.argv[2])
    nfull = int(sys.argv[sys.argv.index("--full") + 1]) if "--full" in sys.argv else 0
    rng = random.Random(seed)
    near, hulls, slabs, torn = candidate_lists()
    W = load(hulls[-1])
    aut = automorphisms(graph_of(W))
    orig = {f: load(f) for f in [near] + slabs + torn}
    for f, B in orig.items():
        assert box_in(B, W), f
    Q0 = load(hulls[0])
    mutdir = os.path.join(HERE, "mut", f"seed{seed}")
    os.makedirs(mutdir, exist_ok=True)
    tally = {}
    log = open(os.path.join(HERE, "out", f"mutate-seed{seed}.log"), "w")
    t0 = time.time()
    for tr in range(ntr):
        cur = dict(orig)                                    # file -> box (changed boxes replaced)
        path = {f: f for f in orig}                         # file -> path given to covercheck
        dropped, removed, desc = set(), [], []
        nm = rng.choice((1, 1, 1, 2, 3))
        for m in range(nm):
            r = rng.random()
            tgt = near if r < 0.15 else rng.choice(slabs) if r < 0.6 else rng.choice(torn)
            if tgt in dropped:
                continue
            B = cur[tgt]
            kind = rng.choice(("shrink",) * 8 + ("grow", "drop", "wrongimage"))
            if tgt == near and kind in ("drop", "wrongimage"):
                kind = "shrink"
            if kind == "drop":
                dropped.add(tgt)
                removed.append((list(B[0]), list(B[1])))
                desc.append(f"drop {os.path.basename(tgt)}")
                continue
            if kind == "wrongimage":
                while True:
                    g = list(range(N))
                    a, b = rng.sample(range(N), 2)
                    g[a], g[b] = g[b], g[a]
                    if tuple(g) not in aut:
                        break
                nb = image(B, g)
                if not box_in(nb, ([-SCALE] * NP, [int(Fraction(19, 25) * SCALE)] * NP)):
                    continue
                removed.append((list(B[0]), list(B[1])))
                cur[tgt] = nb
                desc.append(f"{os.path.basename(tgt)} replaced by its image under the transposition ({a} {b})")
                continue
            special = [i for i in range(NP) if (B[0][i], B[1][i]) != (Q0[0][i], Q0[1][i]) and (B[0][i], B[1][i]) != (W[0][i], W[1][i])]
            i = rng.choice(special) if special and rng.random() < 0.5 else rng.randrange(NP)
            side = rng.randrange(2)
            d = rng.choice((2, 2, 4, 20, 200, 2000))        # units of 1/20000: 1e-4, 2e-4, 1e-3, 1e-2, 1e-1
            lo, hi = list(B[0]), list(B[1])
            if kind == "shrink":
                if hi[i] - lo[i] <= d:
                    continue
                if side == 0:
                    removed.append((list(lo), hi[:i] + [lo[i] + d] + hi[i + 1:]))
                    lo[i] += d
                else:
                    removed.append((lo[:i] + [hi[i] - d] + lo[i + 1:], list(hi)))
                    hi[i] -= d
            else:
                if side == 0:
                    lo[i] = max(-SCALE, lo[i] - d)
                else:
                    hi[i] = min(int(Fraction(19, 25) * SCALE), hi[i] + d)
            cur[tgt] = (lo, hi)
            desc.append(f"{kind} {os.path.basename(tgt)} pair {PAIRS[i]} side {'lo' if side == 0 else 'hi'} by {Fraction(d, SCALE)}")
        if not desc:
            continue
        # write the changed files
        for f in orig:
            if f in dropped:
                continue
            if cur[f] is not orig[f]:
                dst = os.path.join(mutdir, f"t{tr:04d}-" + os.path.basename(f))
                write_cfg(f, dst, newbox=cur[f])
                assert load(dst) == (list(cur[f][0]), list(cur[f][1]))
                path[f] = dst
        cells = [path[f] for f in slabs + torn if f not in dropped]
        cmd = [sys.executable, COVERCHECK, "--near", path[near], "--boxes"] + hulls + ["--cells"] + cells
        p = subprocess.run(cmd, capture_output=True, text=True)
        if "COVER VERIFIED" in p.stdout and p.returncode == 0:
            v1 = "VERIFIED"
        elif "COVER NOT VERIFIED" in p.stdout or (p.returncode == 1 and "FAIL" in p.stdout):
            v1 = "not verified"
        else:
            v1 = "CRASH"
        # the truth
        tagged = []
        for f in [near] + slabs + torn:
            if f in dropped:
                continue
            seen = set()
            for g in aut:
                im = image(cur[f], g)
                key = (tuple(im[0]), tuple(im[1]))
                if key not in seen:
                    seen.add(key)
                    tagged.append((f, im))
        boxes = [b for _, b in tagged]
        truth, wit = "covered", None
        for (rlo, rhi) in removed:
            R = ([max(rlo[i], W[0][i]) for i in range(NP)], [min(rhi[i], W[1][i]) for i in range(NP)])
            res = ec.decide(R, boxes)
            if not res[0]:
                x = res[1]
                assert x is not None and point_in(x, W) and not any(point_in(x, b) for b in boxes), "witness failed"
                truth, wit = "NOT covered", x
                break
        if tr < nfull:
            resf = ec.decide(W, boxes)
            assert resf[0] == (truth == "covered"), ("local and full decision differ", desc)
        key = (v1, truth)
        tally[key] = tally.get(key, 0) + 1
        flag = "   <<<<<< SOUNDNESS ERROR" if (v1 == "VERIFIED" and truth != "covered") else ""
        log.write(f"trial {tr}: {'; '.join(desc)} -> covercheck: {v1}; truth: {truth}{flag}\n")
        if v1 == "CRASH":
            log.write("    stderr: " + p.stderr.strip().splitlines()[-1] + "\n")
        log.flush()
        if flag:
            print(f"trial {tr}: {'; '.join(desc)} -> covercheck: {v1}; truth: {truth}{flag}", flush=True)
            print("   witness:", [(PAIRS[i], fmt(wit[i])) for i in range(NP)], flush=True)
        # remove the copies of this trial unless they show an error
        if not flag:
            for f in orig:
                if path[f] != f:
                    os.remove(path[f])
    print(f"seed {seed}: {sum(tally.values())} trials in {time.time() - t0:.0f} s")
    for k, v in sorted(tally.items()):
        print(f"   covercheck {k[0]:13s} truth {k[1]:12s}: {v}")
    log.close()


if __name__ == "__main__":
    main()
