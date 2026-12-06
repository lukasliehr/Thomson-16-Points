"""Targeted attempts to fool the core check (3) of covercheck.py: changes of the near cell that keep it invariant
under the 12 automorphisms fixing it (so that it still has exactly two images), and of the first box of the chain.
For each: covercheck's verdict against the truth (reviewer's exact subdivision on all of W)."""
import os, sys, subprocess, json
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec
from mutate_test import write_cfg, COVERCHECK

near, hulls, slabs, torn = candidate_lists()
W = load(hulls[-1]); Q0 = load(hulls[0]); NPb = load(near)
aut = automorphisms(graph_of(W))
fixers = [g for g in aut if image(NPb, g) == NPb]
exch = [g for g in aut if image(NPb, g) != NPb]
sw = [i for i in range(NP) if (NPb[0][i], NPb[1][i]) != (Q0[0][i], Q0[1][i])]
Pp = [i for i in sw if NPb[0][i] > Q0[0][i]]; Pm = [i for i in sw if NPb[1][i] < Q0[1][i]]
torb = []                                                   # orbits of pairs under the 12 fixing automorphisms
seen = set()
for i in range(NP):
    if i not in seen:
        o = sorted({perm_on_pairs(g)[i] for g in fixers}); seen |= set(o); torb.append(o)
print("orbits of pairs under the 12 automorphisms that fix the near cell:", sorted(len(o) for o in torb))
mut = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mut", "nearsym")
os.makedirs(mut, exist_ok=True)
cells_orig = {f: load(f) for f in slabs + torn}

def run(label, nearbox=None, chain=None, cellchanges=None):
    npath = near
    if nearbox is not None:
        npath = os.path.join(mut, "near-" + label.replace(" ", "_").replace("/", "_") + ".json")
        write_cfg(near, npath, newbox=nearbox)
    cur = dict(cells_orig)
    paths = {f: f for f in cur}
    for f, box in (cellchanges or {}).items():
        cur[f] = box
        paths[f] = os.path.join(mut, label.replace(" ", "_").replace("/", "_") + "-" + os.path.basename(f))
        write_cfg(f, paths[f], newbox=box)
    cpaths = []
    for k, b in enumerate(chain or []):
        if isinstance(b, str):
            cpaths.append(b)
        else:
            p = os.path.join(mut, f"chain{k}-" + label.replace(" ", "_").replace("/", "_") + ".json")
            write_cfg(hulls[0], p, newbox=b)
            cpaths.append(p)
    if not cpaths:
        cpaths = hulls
    cmd = [sys.executable, COVERCHECK, "--near", npath, "--boxes"] + cpaths + ["--cells"] + [paths[f] for f in slabs + torn]
    p = subprocess.run(cmd, capture_output=True, text=True)
    v1 = "VERIFIED" if ("COVER VERIFIED" in p.stdout and p.returncode == 0) else ("CRASH: " + p.stderr.strip().splitlines()[-1] if p.stderr.strip() else "not verified")
    nb = nearbox if nearbox is not None else NPb
    tagged = [(near, image(nb, g)) for g in (aut[0], exch[0])]
    assert len({(tuple(image(nb, g)[0]), tuple(image(nb, g)[1])) for g in aut}) in (1, 2) or True
    tagged = []
    seen = set()
    for g in aut:
        im = image(nb, g); key = (tuple(im[0]), tuple(im[1]))
        if key not in seen:
            seen.add(key); tagged.append(im)
    for f in slabs + torn:
        seen = set()
        for g in aut:
            im = image(cur[f], g); key = (tuple(im[0]), tuple(im[1]))
            if key not in seen:
                seen.add(key); tagged.append(im)
    res = ec.decide(W, tagged)
    truth = "covered" if res[0] else "NOT covered"
    if not res[0]:
        x = res[1]
        assert x is not None and point_in(x, W) and not any(point_in(x, b) for b in tagged)
    fails = [l for l in p.stdout.splitlines() if l.startswith("FAIL")]
    flag = "   <<<<<< SOUNDNESS ERROR" if (v1 == "VERIFIED" and truth != "covered") else ""
    print(f"{label}: covercheck {v1} ({len(fails)} FAIL lines{': ' + fails[0][:90] if fails else ''}); truth {truth}{flag}", flush=True)

def nearmod(fn):
    lo, hi = list(NPb[0]), list(NPb[1])
    fn(lo, hi)
    assert all(lo[i] < hi[i] for i in range(NP))
    b = (lo, hi)
    assert all(image(b, g) == b for g in fixers), "not invariant under the fixing automorphisms"
    return b

u = 2                                                       # 1/10000 in the reviewer's units
for d in (1, 2, 3, 50):
    def f(lo, hi, d=d):
        for i in Pp: lo[i] += d * u
        for i in Pm: hi[i] -= d * u
    run(f"near cut moved inwards by {d}/10000 (N+ smaller)", nearbox=nearmod(f))
for d in (1, 300, 600, 601):
    def f(lo, hi, d=d):
        for i in Pp: lo[i] -= d * u
        for i in Pm: hi[i] += d * u
    run(f"near cut moved outwards by {d}/10000 (N+ larger)", nearbox=nearmod(f))
def f(lo, hi):
    for i in Pp: lo[i] += 700 * u                           # cut 0.04 on the G* side of the saddle: N+ and N- no longer overlap
    for i in Pm: hi[i] -= 700 * u
run("near cut 0.04 beyond the saddle on the side of G* (a gap between N+ and N-)", nearbox=nearmod(f))
def f(lo, hi):
    for i in Pp: hi[i] -= 1 * u                             # far end lowered: cut from both sides
    for i in Pm: lo[i] += 1 * u
run("near cell: far ends of the swapped pairs moved in by 1/10000", nearbox=nearmod(f))
for o in torb:
    if set(o) & set(sw):
        continue
    for side in (0, 1):
        def f(lo, hi, o=o, side=side):
            for i in o:
                if side == 0: lo[i] += 1 * u
                else: hi[i] -= 1 * u
        try:
            b = nearmod(f)
        except AssertionError:
            continue
        run(f"near cell: the {len(o)} pairs of the orbit of {PAIRS[o[0]]} cut by 1/10000 on side {'lo' if side == 0 else 'hi'}", nearbox=b)
# first box of the chain changed (a hint only: the truth does not change)
for d in (1, 2):
    lo = [Q0[0][i] + d * u for i in range(NP)]; hi = [Q0[1][i] - d * u for i in range(NP)]
    run(f"first box of the chain shrunk by {d}/10000 at every end", chain=[(lo, hi)] + hulls[1:])
lo = [max(W[0][i], Q0[0][i] - u) for i in range(NP)]; hi = [min(W[1][i], Q0[1][i] + u) for i in range(NP)]
run("first box of the chain enlarged by 1/10000 at every end", chain=[(lo, hi)] + hulls[1:])
# the first box replaced by the intersection of N+ and N- (then nothing is cut, and the first layer has to do everything)
NM = image(NPb, exch[0])
lo = [max(NPb[0][i], NM[0][i]) for i in range(NP)]; hi = [min(NPb[1][i], NM[1][i]) for i in range(NP)]
run("first box = intersection of N+ and N-, then hull0.12, ...", chain=[(lo, hi)] + hulls)
# torn cells: every torn cell's own two ends moved by 1/10000 away from the cuts (they then only touch N+ / N-)
ch = {}
for f in torn:
    B = cells_orig[f]; lo, hi = list(B[0]), list(B[1])
    for i in range(NP):
        if (B[0][i], B[1][i]) != (Q0[0][i], Q0[1][i]):
            if B[0][i] > Q0[0][i]: lo[i] += u
            else: hi[i] -= u
    ch[f] = (lo, hi)
run("all torn cells: both cuts moved by 1/10000 away from the saddle (they touch N+ / N-)", cellchanges=ch)
ch2 = {}
for f in torn:
    B = cells_orig[f]; lo, hi = list(B[0]), list(B[1])
    for i in range(NP):
        if (B[0][i], B[1][i]) != (Q0[0][i], Q0[1][i]):
            if B[0][i] > Q0[0][i]: lo[i] += 2 * u
            else: hi[i] -= 2 * u
    ch2[f] = (lo, hi)
run("all torn cells: both cuts moved by 2/10000 away from the saddle (an open gap)", cellchanges=ch2)
