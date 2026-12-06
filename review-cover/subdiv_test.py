"""covercheck.py as changed at 10:17 (find() now also accepts a box that is cut into products of pieces):
one slab replaced (i) by its two exact halves along another pair, (ii) by two halves with a gap of 2/10000 (a real hole)."""
import os, sys, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec
from mutate_test import write_cfg, COVERCHECK
near, hulls, slabs, torn = candidate_lists()
W = load(hulls[-1]); aut = automorphisms(graph_of(W))
S = [f for f in slabs if f.endswith("b12_15-p0_2-lo.json")][0]
B = load(S); r = IDX[(8, 14)]
m = ((B[0][r] + B[1][r]) // 4) * 2                           # a multiple of 1/10000 inside the interval
mut = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mut", "sub"); os.makedirs(mut, exist_ok=True)
for label, gap in (("exact halves", 0), ("halves with a gap of 2/10000", 4)):
    a = (list(B[0]), B[1][:r] + [m] + B[1][r + 1:]); b = (B[0][:r] + [m + gap] + B[0][r + 1:], list(B[1]))
    pa, pb = os.path.join(mut, f"a{gap}.json"), os.path.join(mut, f"b{gap}.json")
    write_cfg(S, pa, newbox=a); write_cfg(S, pb, newbox=b)
    cells = [f for f in slabs + torn if f != S] + [pa, pb]
    p = subprocess.run([sys.executable, COVERCHECK, "--near", near, "--boxes"] + hulls + ["--cells"] + cells, capture_output=True, text=True)
    fails = [l for l in p.stdout.splitlines() if l.startswith("FAIL")]
    v1 = "VERIFIED" if "COVER VERIFIED" in p.stdout and p.returncode == 0 else "not verified"
    tagged = ec.all_images([near] + cells, aut)
    truth = True
    if gap:
        R = (B[0][:r] + [m] + B[0][r + 1:], B[1][:r] + [m + gap] + B[1][r + 1:])
        res = ec.decide(R, [x for _, x in tagged]); truth = res[0]
        if not truth:
            assert not any(point_in(res[1], x) for _, x in tagged) and point_in(res[1], W)
    print(f"{label}: covercheck (version of 10:17) {v1}, {len(fails)} FAIL lines{(': ' + fails[0][:150]) if fails else ''}; truth: {'covered' if truth else 'NOT covered'}")
