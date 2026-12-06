"""Reviewer's own exact decision procedure: is a box R contained in a union of boxes D_1, ..., D_m?

It does not use the nested boxes, the layers or the core argument of covercheck.py.  Method (subdivision):
    * if R is contained in some D: done;
    * otherwise take the D that meets the interior of R and has the fewest faces cutting through R, cut R in two along
      one of these faces (both parts keep a nonempty interior), and treat both parts;
    * if no D meets the interior of R: R is not covered, and an interior point of R is returned as a witness (it is then
      tested directly against every D).
Every cut is at an end of some D that lies strictly inside the interval of R, so the procedure ends, and its answer is
exact in integer arithmetic: "covered" means every leaf is contained in one D.

    python3 exact_cover.py candidate [--drop NAME ...] [--old-torn]
    python3 exact_cover.py graph g001 [g002 ...] | graph all
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *


def decide(R, boxes, max_nodes=2000000, verbose=False):
    """(True, stats) if R is contained in the union of the boxes, else (False, witness point, leaf box, stats)."""
    for i in range(NP):
        assert R[0][i] < R[1][i], "R must have a nonempty interior"
    stack = [(list(R[0]), list(R[1]), list(range(len(boxes))))]
    nodes = leaves = 0
    used = set()
    t0 = time.time()
    while stack:
        rlo, rhi, cand = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            raise RuntimeError("too many nodes")
        best = None                                         # (number of cutting faces, k, first cutting face)
        keep = []
        inside = None
        for k in cand:
            dlo, dhi = boxes[k]
            nv, first, meets = 0, None, True
            for i in range(NP):
                a, b, ra, rb = dlo[i], dhi[i], rlo[i], rhi[i]
                if a > ra:
                    if a >= rb:
                        meets = False
                        break
                    nv += 1
                    if first is None:
                        first = (i, 0, a)
                if b < rb:
                    if b <= ra:
                        meets = False
                        break
                    nv += 1
                    if first is None:
                        first = (i, 1, b)
            if not meets:
                continue
            if nv == 0:
                inside = k
                break
            keep.append(k)
            if best is None or nv < best[0]:
                best = (nv, k, first)
        if inside is not None:
            leaves += 1
            used.add(inside)
            continue
        if best is None:                                    # no box meets the interior of this part of R
            x = [(rlo[i] + rhi[i]) // 2 for i in range(NP)]
            if any(not (rlo[i] < x[i] < rhi[i]) for i in range(NP)):
                x = None                                    # interval of width 1 unit: no integer interior point
            return False, x, (rlo, rhi), dict(nodes=nodes, leaves=leaves)
        i, side, c = best[2]
        assert rlo[i] < c < rhi[i]
        out_lo, out_hi, in_lo, in_hi = list(rlo), list(rhi), list(rlo), list(rhi)
        if side == 0:                                       # D starts at c: the part below c is outside D at i
            out_hi[i] = c
            in_lo[i] = c
        else:
            out_lo[i] = c
            in_hi[i] = c
        stack.append((out_lo, out_hi, keep))
        stack.append((in_lo, in_hi, keep))                  # treated first
        if verbose and nodes % 500 == 0:
            print(f"   ... {nodes} nodes, {leaves} leaves, stack {len(stack)}, {time.time() - t0:.0f} s", flush=True)
    return True, dict(nodes=nodes, leaves=leaves, used=used, secs=time.time() - t0)


def all_images(files, aut):
    """[(file, box)] for the distinct images of the boxes of the files."""
    out = []
    for f in files:
        B = load(f)
        seen = set()
        for g in aut:
            im = image(B, g)
            key = (tuple(im[0]), tuple(im[1]))
            if key not in seen:
                seen.add(key)
                out.append((f, im))
    return out


def verify_witness(x, tagged):
    """Direct test of a witness point against every image."""
    return [f for f, D in tagged if point_in(x, D)]


def run_candidate(drop=(), old_torn=False, extra_cells=(), near_file=None, quiet=False):
    near, hulls, slabs, torn = candidate_lists()
    if near_file:
        near = near_file
    cells = [f for f in slabs + torn if not any(d in os.path.basename(f) for d in drop)] + list(extra_cells)
    if old_torn:
        cells = [f for f in cells if "torn0-p0_7" not in f]
    W = load(hulls[-1])
    aut = automorphisms(graph_of(W))
    tagged = all_images([near] + cells, aut)
    res = decide(W, [b for _, b in tagged], verbose=not quiet)
    if res[0]:
        st = res[1]
        usedfiles = {tagged[k][0] for k in st["used"]}
        if not quiet:
            print(f"COVERED (reviewer's subdivision): W is contained in the union of {len(tagged)} images of {len(cells)} cells and the near cell; "
                  f"{st['nodes']} nodes, {st['leaves']} leaves, {st['secs']:.0f} s; files used at a leaf: {len(usedfiles)} of {len(cells) + 1}")
        return True, None
    _, x, leaf, st = res
    hit = verify_witness(x, tagged) if x is not None else None
    if not quiet:
        print(f"NOT COVERED (reviewer's subdivision) after {st['nodes']} nodes: witness point in no image: {hit == []}")
    return False, (x, leaf, hit)


def run_graph(name, quiet=False, drop=()):
    whole, cells = graph_lists()[name]
    cells = [f for f in cells if not any(d in os.path.basename(f) for d in drop)]
    W = load(whole)
    aut = automorphisms(graph_of(W))
    tagged = all_images(cells, aut)
    res = decide(W, [b for _, b in tagged])
    if res[0]:
        st = res[1]
        usedfiles = {tagged[k][0] for k in st["used"]}
        if not quiet:
            print(f"{name}: COVERED; {len(aut)} automorphisms, {len(cells)} cells, {len(tagged)} images, {st['nodes']} nodes, "
                  f"{st['leaves']} leaves; cells used at a leaf: {len(usedfiles)}")
        return True
    _, x, leaf, st = res
    hit = verify_witness(x, tagged) if x is not None else None
    if not quiet:
        print(f"{name}: NOT COVERED; witness in no image: {hit == []}")
    return False


if __name__ == "__main__":
    if sys.argv[1] == "candidate":
        drop, old = [], False
        a = sys.argv[2:]
        while a:
            if a[0] == "--drop":
                drop.append(a[1]); a = a[2:]
            elif a[0] == "--old-torn":
                old = True; a = a[1:]
            else:
                raise SystemExit("bad argument")
        ok, w = run_candidate(drop, old)
        if not ok and w[0] is not None:
            x, leaf, hit = w
            print("   leaf box differs from W at:", [(PAIRS[i], fmt(leaf[0][i]), fmt(leaf[1][i])) for i in range(NP)][:0])
        sys.exit(0 if ok else 1)
    if sys.argv[1] == "graph":
        names = sys.argv[2:]
        if names == ["all"]:
            names = sorted(graph_lists())
        allok = True
        for n in names:
            allok &= run_graph(n)
        print("ALL COVERED" if allok else "SOME NOT COVERED")
        sys.exit(0 if allok else 1)
