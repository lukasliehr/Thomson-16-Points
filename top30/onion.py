"""The cover of the contact cell of the candidate at a contact threshold theta by shells around its two copies.

G* = Gram matrix of X*, G' = its mirror copy in the labels that give the same contact graph (mkinv16.setup).  H_b = the
smallest box that contains B(G*, b) and B(G', b), cut to the contact cell W of the graph at theta (edges in [theta, top],
other pairs in [-1, theta]).  Inside H_0.12 the cover is that of 3.4 of STRATEGY.md (near-side cells, torn cells).  Outside
it this program lists the slabs of the shells b_0 = 0.12 < b_1 < ... < b_m = W:
    S(k, p, side) = { p between its interval of H_{b_{k-1}} and its interval of H_{b_k}, on the given side;
                      every other pair in its interval of H_{b_k} }
one pair p for every orbit of the 24 automorphisms of the graph.  Together with H_0.12 the slabs of all pairs and both
sides cover W.  A slab holds neither copy.  For each slab: the least energy found (constrained minimisation: an UPPER
estimate of its minimum); a bound must exceed E* on each slab, so the least energy is what the gap of the bound has to
stay below.  Floating point; evidence only.

    python onion.py table [theta=3/10] [shells=0.12,0.15,0.20,0.25]            (run it from src/)
    python onion.py make OUTDIR K I J SIDE [theta=3/10] [shells=...]           writes the cell of the slab S(K, (I,J), SIDE)
                                                                               (SIDE: lo | hi; degree 6, two-point terms 12)
    python onion.py make OUTDIR box K | near K R1 [theta=...] [shells=...]     the box H_{b_K} cut to W, or its near side
    python onion.py make OUTDIR hull B [B ...]                                 the boxes H_B cut to W, named by radius (B = W: W)
    python onion.py table near=R1 ...                                          the slabs cut to the near side of G* (every
                                                                               swapped pair at least R1 beyond the saddle)
    python onion.py make OUTDIR K I J SIDE near=R1                             such a slab
    python onion.py torn [r=0.03] ...                                          least energies of the 29 torn cells in every box
                                                                               (one for every orbit of the automorphisms)
    python onion.py make OUTDIR tornall K R                                    the 29 torn cells inside the box K
    python onion.py make OUTDIR tornpq K PI PJ QI QJ R                         the torn cell T((PI,PJ), (QI,QJ)) inside the box K
    python onion.py make OUTDIR torn K I J R                                   the same for the first pair P+[0] (old names)
    python onion.py least K I J SIDE [near=R1]  |  least torn K I J R            the least energy of one such cell to six digits,
                                                                               and on which side of the saddle its minimiser lies
"""
import json
import os
import sys
from fractions import Fraction as F

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import multiprocessing as mp  # noqa: E402

import numpy as np  # noqa: E402

import geo16 as g  # noqa: E402
import mkinv16 as mi  # noqa: E402

N = 16
TOP = 0.76


def boxes(c, theta, shells):
    """[(lo, hi)] for H_{b_0}, ..., H_{b_{m-1}}, W."""
    A = c["G"] >= 0.4
    np.fill_diagonal(A, False)
    lw = np.where(A, theta, -1.0)
    hw = np.where(A, TOP, theta)
    out = []
    for b in shells:
        lo, hi = mi.hull(c, b)
        out.append((np.maximum(lo, lw), np.minimum(hi, hw)))
    out.append((lw, hw))
    return out, A


def slab(B, k, p, side):
    """Bounds of S(k, p, side), or None if it is empty.  k = 1, ..., len(B) - 1."""
    lo, hi = B[k][0].copy(), B[k][1].copy()
    i, j = p
    if side == "lo":
        a, b = B[k][0][i, j], B[k - 1][0][i, j]
    else:
        a, b = B[k - 1][1][i, j], B[k][1][i, j]
    if b - a < 1e-9:
        return None
    lo[i, j] = lo[j, i] = a
    hi[i, j] = hi[j, i] = b
    return lo, hi


def near_cut(c, lo, hi, r1):
    """The near side of G*: every swapped pair at least r1 beyond its saddle value towards its value in G*."""
    lo, hi = lo.copy(), hi.copy()
    for q in c["Pp"]:
        lo[q] = lo[q[::-1]] = max(lo[q], c["GS"][q] + r1)
    for q in c["Pm"]:
        hi[q] = hi[q[::-1]] = min(hi[q], c["GS"][q] - r1)
    return lo, hi


def torn_cut(c, lo, hi, r, q):
    """Torn cell: the swapped pair P+[0] at least r on the side of G*, the swapped pair q at least r on the side of G'."""
    lo, hi = lo.copy(), hi.copy()
    p0 = c["Pp"][0]
    lo[p0] = lo[p0[::-1]] = max(lo[p0], c["GS"][p0] + r)
    if q in c["Pp"]:
        hi[q] = hi[q[::-1]] = min(hi[q], c["GS"][q] - r)
    else:
        lo[q] = lo[q[::-1]] = max(lo[q], c["GS"][q] + r)
    return lo, hi


def torn_cut2(c, lo, hi, r, p, q):
    """Torn cell T(p, q): the swapped pair p at least r beyond its saddle value towards its value in G*, the swapped pair q
    at least r towards its value in G'.  (A pair of P+ is HIGHER in G* than at the saddle, a pair of P- lower.)"""
    lo, hi = lo.copy(), hi.copy()
    Pp = [tuple(sorted(x)) for x in c["Pp"]]
    p, q = tuple(sorted(p)), tuple(sorted(q))
    if p in Pp:
        lo[p] = lo[p[::-1]] = max(lo[p], c["GS"][p] + r)
    else:
        hi[p] = hi[p[::-1]] = min(hi[p], c["GS"][p] - r)
    if q in Pp:
        hi[q] = hi[q[::-1]] = min(hi[q], c["GS"][q] - r)
    else:
        lo[q] = lo[q[::-1]] = max(lo[q], c["GS"][q] + r)
    return lo, hi


def torn_reps(c, auts):
    """One torn cell T(p, q) for every orbit of the 24 automorphisms: [(p, q, size of the orbit, type)].

    An automorphism that fixes G* maps T(p, q) to T(g p, g q); one that exchanges G* and G' exchanges the two sides and
    maps it to T(g q, g p).  So the 24 * 23 cells form 29 orbits, not 23 (1 December 2026: the list T(P+[0], q), q != P+[0],
    of Section 3.4 hits 20 of them, three twice, and none of the 9 orbits in which a pair of P- stands on the side of G*
    and a pair of P+ on the side of G').  Type: '+' or '-' for the class of p, then of q.  An orbit of 12 cells: the cell
    is mapped to itself by a reflection (tbsym.py / symcert2.py solve it with a group of order two)."""
    Pp = [tuple(sorted(x)) for x in c["Pp"]]
    Pm = [tuple(sorted(x)) for x in c["Pm"]]
    sw = Pp + Pm
    fix = [bool(np.abs(c["G"][np.ix_(q, q)] - c["G"]).max() < 1e-8) for q in auts]
    assert sum(fix) == 12
    img = lambda q, x: tuple(sorted((q[x[0]], q[x[1]])))
    seen, out = set(), []
    for p in sw:
        for q in sw:
            if p == q or (p, q) in seen:
                continue
            orb = set()
            for a, f in zip(auts, fix):
                x, y = img(a, p), img(a, q)
                orb.add((x, y) if f else (y, x))
            seen |= orb
            best = min(orb, key=lambda x: (x[0] != Pp[0], x[0] != Pm[0], x))        # P+[0] first if the orbit has it, then P-[0]
            out.append((best[0], best[1], len(orb), ("+" if best[0] in Pp else "-") + ("+" if best[1] in Pp else "-")))
    return sorted(out, key=lambda x: (x[3], x[0], x[1]))


def least(a):
    lo, hi, starts = a
    E, X = g.cell_min(lo, hi, starts)
    return E if X is not None else float("inf")


def main():
    cmd = sys.argv[1]
    kw = dict(x.split("=") for x in sys.argv[2:] if "=" in x)
    pos = [x for x in sys.argv[2:] if "=" not in x]
    theta = float(F(kw.get("theta", "3/10")))
    shells = [float(x) for x in kw.get("shells", "0.12,0.15,0.20,0.25").split(",")]
    c = mi.setup()
    B, A = boxes(c, theta, shells)
    auts = g.automorphisms(A)
    assert len(auts) == 24
    if cmd == "make" and pos[1] in ("box", "near"):
        # box K: the box H_{b_K} cut to W (K = len(shells): W itself); near K R1: its near side, the swapped pairs at
        # least R1 beyond their saddle value on the side of G* (R1 may be negative).  Both are invariant: tbsym.py.
        outdir, k = pos[0], int(pos[2])
        lo, hi = B[k][0].copy(), B[k][1].copy()
        th = kw.get("theta", "3/10").replace("/", "_")
        name = f"onion-th{th}-box{k}"
        if pos[1] == "near":
            r1 = float(pos[3])
            for q in c["Pp"]:
                lo[q] = lo[q[::-1]] = max(lo[q], c["GS"][q] + r1)
            for q in c["Pm"]:
                hi[q] = hi[q[::-1]] = min(hi[q], c["GS"][q] - r1)
            name = f"onion-th{th}-near{k}-r{pos[3]}"
        cfg = mi.config(c, lo, hi, name, note=f"{pos[1]} {pos[2:]} of the shells {shells} at theta {theta}")
        cfg["zonal"], cfg["minor_deg"] = 12, 12
        json.dump(cfg, open(os.path.join(outdir, name + ".json"), "w"))
        print(name)
        return
    if cmd == "make" and pos[1] == "hull":
        # hull B [B ...]: the box H_B cut to W, named by its radius (B = W: the cell W itself); for covercheck.py
        th = kw.get("theta", "3/10").replace("/", "_")
        for b in pos[2:]:
            Bb, _ = boxes(c, theta, [] if b == "W" else [float(b)])
            name = f"onion-th{th}-hull{b}"
            cfg = mi.config(c, Bb[0][0], Bb[0][1], name, note=f"the box H_{b} cut to W at theta {theta}")
            cfg["zonal"], cfg["minor_deg"] = 12, 12
            json.dump(cfg, open(os.path.join(pos[0], name + ".json"), "w"))
            print(name)
        return
    if cmd == "make" and pos[1] in ("tornpq", "tornall"):
        # tornpq K PI PJ QI QJ R: the torn cell T((PI,PJ), (QI,QJ)) inside the box K; tornall K R: one cell for every
        # orbit of the 24 automorphisms (29 cells), with the size of its orbit (12: the cell has a symmetry of order two)
        outdir, k = pos[0], int(pos[2])
        th = kw.get("theta", "3/10").replace("/", "_")
        if pos[1] == "tornpq":
            todo, rs = [((int(pos[3]), int(pos[4])), (int(pos[5]), int(pos[6])), 0, "")], pos[7]
        else:
            todo, rs = torn_reps(c, auts), pos[3]
        for (pp, qq, size, typ) in todo:
            lo, hi = torn_cut2(c, B[k][0], B[k][1], float(rs), pp, qq)
            name = f"onion-th{th}-torn{k}-p{pp[0]}_{pp[1]}-q{qq[0]}_{qq[1]}-r{rs}"
            cfg = mi.config(c, lo, hi, name, note=f"torn cell T({pp}, {qq}) in the box {k} of {shells} at theta {theta}: the first pair at least "
                                                  f"{rs} beyond the saddle towards G*, the second towards G'")
            cfg["zonal"], cfg["minor_deg"] = 12, 12
            json.dump(cfg, open(os.path.join(outdir, name + ".json"), "w"))
            print(name, f"orbit {size} type {typ}" if size else "")
        return
    if cmd == "make" and pos[1] == "torn":
        # torn K I J R: inside the box K, the swapped pair P+[0] at least R on the side of G*, the swapped pair (I, J) at
        # least R on the side of G' (no symmetry)
        outdir, k, q, r = pos[0], int(pos[2]), (int(pos[3]), int(pos[4])), float(pos[5])
        lo, hi = torn_cut(c, B[k][0], B[k][1], r, q)
        name = f"onion-th{kw.get('theta', '3/10').replace('/', '_')}-torn{k}-q{q[0]}_{q[1]}-r{pos[5]}"
        cfg = mi.config(c, lo, hi, name, note=f"torn cell in the box {k} of {shells} at theta {theta}")
        cfg["zonal"], cfg["minor_deg"] = 12, 12
        json.dump(cfg, open(os.path.join(outdir, name + ".json"), "w"))
        print(name)
        return
    if cmd == "make":
        outdir, k, i, j, side = pos[0], int(pos[1]), int(pos[2]), int(pos[3]), pos[4]
        s = slab(B, k, (i, j), side)
        assert s is not None, "empty slab"
        band = f"b{round(100 * shells[k - 1])}_{'W' if k == len(B) - 1 else round(100 * shells[k])}"      # the two radii of the shell
        name = f"onion-th{kw.get('theta', '3/10').replace('/', '_')}-{band}-p{i}_{j}-{side}"
        if "near" in kw:                                   # the part of the slab on the near side of G*
            s = near_cut(c, s[0], s[1], float(kw["near"]))
            name += f"-near{kw['near']}"
        cfg = mi.config(c, s[0], s[1], name, note=f"shell {k} of {shells} at theta {theta}: pair ({i},{j}) on the side {side}")
        cfg["zonal"], cfg["minor_deg"] = 12, 12
        json.dump(cfg, open(os.path.join(outdir, name + ".json"), "w"))
        print(name)
        return
    rng = np.random.default_rng(1)
    base = [c["X"], c["Xc"], c["S"]]
    if cmd == "least":
        # least K I J SIDE [near=R1] | least torn K I J R: the least energy found in one cell, to six digits, and where
        # its minimiser lies with respect to the saddle (how many of the 24 swapped pairs are at least 0.03 beyond their
        # saddle value towards G*, how many towards G')
        starts = base + [g.normalize(Z + sg * rng.normal(size=Z.shape)) for Z in base for sg in (0.02, 0.05, 0.08, 0.12)]
        if pos[0] == "torn":
            k, q, r = int(pos[1]), (int(pos[2]), int(pos[3])), float(pos[4])
            lo, hi = torn_cut(c, B[k][0], B[k][1], r, q)
            what = f"torn cell q = {q}, r = {r}, in the box {k}"
        else:
            k, i, j, side = int(pos[0]), int(pos[1]), int(pos[2]), pos[3]
            s = slab(B, k, (i, j), side)
            assert s is not None, "empty slab"
            lo, hi = s
            what = f"slab of the shell {k}, pair ({i},{j}), side {side}"
            if "near" in kw:
                lo, hi = near_cut(c, lo, hi, float(kw["near"]))
                what += f", near side with the cut {kw['near']}"
        E, X = g.cell_min(lo, hi, starts)
        if X is None:
            print(f"{what}: no configuration found")
            return
        G = X @ X.T
        ds = [G[p] - c["GS"][p] for p in c["Pp"]] + [c["GS"][p] - G[p] for p in c["Pm"]]          # positive: towards G*
        print(f"{what}: least energy - E* = {E - c['E']:.6f}; of the 24 swapped pairs {sum(d >= 0.03 for d in ds)} are at least 0.03 on the side of G*, "
              f"{sum(d <= -0.03 for d in ds)} on the side of G' (range {min(ds):+.3f} to {max(ds):+.3f})")
        return
    if cmd == "torn":
        # least energy of the 23 torn cells (up to the 24 automorphisms) inside every box
        r = float(kw.get("r", 0.03))
        starts = base + [g.normalize(Z + sg * rng.normal(size=Z.shape)) for Z in base for sg in (0.02, 0.05, 0.08)]
        reps = torn_reps(c, auts)
        qs = [(pp, qq) for (pp, qq, size, typ) in reps]
        jobs = [torn_cut2(c, B[k][0], B[k][1], r, pp, qq) + (starts,) for (pp, qq) in qs for k in range(len(B))]
        with mp.Pool(int(kw.get("procs", 4))) as pool:
            res = pool.map(least, jobs)
        names = [f"H_{b:.2f}" for b in shells] + ["W"]
        print(f"torn cells T(p, q): the swapped pair p at least {r} on the side of G*, the swapped pair q at least {r} on the side of G'; "
              f"theta {theta}; one cell for each of the {len(reps)} orbits of the 24 automorphisms")
        print("   p        q        orbit type  " + "  ".join(f"{n:>7s}" for n in names))
        for a, (pp, qq, size, typ) in enumerate(reps):
            row = [res[a * len(B) + k] - c["E"] for k in range(len(B))]
            print(f"   ({pp[0]:2d},{pp[1]:2d})  ({qq[0]:2d},{qq[1]:2d})  {size:5d}  {typ}   " + "  ".join(f"{x:7.4f}" for x in row))
        for k in range(len(B)):
            col = sorted(res[a * len(B) + k] - c["E"] for a in range(len(qs)))
            print(f"   {names[k]}: smallest {col[0]:.4f}, median {col[len(col) // 2]:.4f}, largest {col[-1]:.4f}")
        return
    if "near" in kw:                                       # near-side slabs: orbits under the 12 symmetries of G*
        auts = [q for q in auts if np.abs(c["G"][np.ix_(q, q)] - c["G"]).max() < 1e-8]
        assert len(auts) == 12
    starts = base + [g.normalize(Z + sg * rng.normal(size=Z.shape)) for Z in base for sg in (0.02, 0.05)]
    seen, reps = set(), []
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) not in seen:
                orb = {tuple(sorted((q[i], q[j]))) for q in auts}
                seen |= orb
                reps.append((i, j, len(orb)))
    jobs, meta = [], []
    for k in range(1, len(B)):
        for (i, j, no) in reps:
            for side in ("lo", "hi"):
                s = slab(B, k, (i, j), side)
                if s is None:
                    continue
                if "near" in kw:
                    s = near_cut(c, s[0], s[1], float(kw["near"]))
                    if np.any((s[1] - s[0])[g.IU] < -1e-12):       # the cut leaves nothing of this slab
                        continue
                jobs.append((s[0], s[1], starts))
                meta.append((k, i, j, no, side, s[0][i, j], s[1][i, j]))
    with mp.Pool(int(kw.get("procs", 4))) as pool:
        res = pool.map(least, jobs)
    names = [f"{b:.2f}" for b in shells] + ["W"]
    print(f"theta {theta}; shells {names}; {len(reps)} orbits of pairs under the {len(auts)} automorphisms" + (f"; near side, cut {kw['near']}" if "near" in kw else "") + f"; E* = {c['E']:.12f}")
    for k in range(1, len(B)):
        rows = sorted((E - c["E"], m) for E, m in zip(res, meta) if m[0] == k)
        fin = [r for r in rows if np.isfinite(r[0])]
        print(f"shell {k}: between H_{names[k - 1]} and {'W' if k == len(B) - 1 else 'H_' + names[k]}: {len(rows)} slabs, {len(fin)} with a configuration; "
              f"least energies: smallest {fin[0][0]:.4f}, median {fin[len(fin) // 2][0]:.4f}, largest {fin[-1][0]:.4f}")
        for e, (kk, i, j, no, side, a, b) in rows:
            print(f"     ({i:2d},{j:2d}) orbit {no:2d}  G* {c['G'][i, j]:+.4f}  G' {c['Gm'][i, j]:+.4f}  {side}  [{a:+.4f}, {b:+.4f}]   {e:.4f}" if np.isfinite(e)
                  else f"     ({i:2d},{j:2d}) orbit {no:2d}  G* {c['G'][i, j]:+.4f}  G' {c['Gm'][i, j]:+.4f}  {side}  [{a:+.4f}, {b:+.4f}]   no configuration found")


if __name__ == "__main__":
    main()
