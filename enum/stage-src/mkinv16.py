"""Invariant cells of the cover between the two copies of G* in the contact cell of X*, and least energies on them.

G* = Gram matrix of X*; G' = its second copy (G* relabelled by an automorphism of the contact graph that is not a symmetry);
G_S = Gram matrix of the T_d saddle in the matching labels.  The 24 "swapped" pairs: P+ (12 pairs at 0.0019 in G*, at -0.1651
in G') and P- (12 pairs at -0.1651 in G*, at 0.0019 in G'); all of them are at -0.0838 in G_S.

Cells (every point a class; product of intervals; all are invariant under the symmetry group T of G*, the first two under
all 24 automorphisms):
  hull R          smallest box containing B(G*, R) and B(G', R)
  mid  R [B]      the swapped pairs within R of their value in G_S, the other pairs in the hull with radius B (0.12)
  near R1 D B [C] "near side" of the saddle: pairs of P+ in [G_S + R1, G* + D], pairs of P- in [G* - D, G_S - R1], the other
                  pairs in the hull with R = B.  Contains G*, not G' and (for R1 > 0) not G_S.  With C > 0 the configuration
                  file asks for a bound of the penalized energy E - C sum (t - t*)^2.

usage: mkinv16.py make OUTDIR hull R | mid R | near R1 D B [C]      writes OUTDIR/NAME.json (format of tbx.py / tbsym.py)
       mkinv16.py make OUTDIR torn R R1 B I J  one torn cell (no symmetry): hull with radius B, the first pair of P+ at
                                               least R on the near side, the swapped pair (I, J) at most R1 on the near side
       mkinv16.py oracle near R1 D B C         least value of the penalized energy found in the cell (0: the minimum is X*)
       mkinv16.py torn R R1 [B=0.12]           least energy found on the 23 "torn" cells inside the hull (R = B): one fixed
                                               pair of P+ at least R on the near side of its saddle value, another swapped
                                               pair not R1 on the near side
       mkinv16.py outside B [merged|merged2]   least energy on the slabs "one pair outside its interval of the hull" of the
                                               contact cell of X*; merged: the 12 edges at 0.4725 free in [-1, top];
                                               merged2: the 24 edges at 0.4725 or 0.5785 down to the lower end of the hull
       mkinv16.py edge V [V ...]               least energy on the cell of the contact graph without one edge at 0.4725,
                                               that pair at most V
Floating point; evidence only.
"""
import sys, os, json
import numpy as np
from scipy.optimize import minimize
import geo16 as g
import mk16

N = 16
TOP = 0.76
IU = g.IU


def setup():
    X, _ = g.load_candidate()
    X = g.relax(X)
    G = X @ X.T
    A = g.contact(X, 0.40)
    sig = [q for q in g.automorphisms(A) if np.abs(G[np.ix_(q, q)] - G).max() > 1e-8][0]
    Gm = G[np.ix_(sig, sig)]
    S = g.normalize(np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3))
    d, perm = g.kabsch_match(X, S)
    S = S[perm]
    GS = S @ S.T
    Pp = [(i, j) for i in range(N) for j in range(i + 1, N) if abs(G[i, j] - 0.0019) < 1e-3]
    Pm = [(i, j) for i in range(N) for j in range(i + 1, N) if abs(G[i, j] + 0.1651) < 1e-3]
    assert len(Pp) == 12 and len(Pm) == 12
    assert all(abs(GS[p] + 0.0838) < 1e-3 for p in Pp + Pm), "saddle not in the matching labels"
    assert all(abs(Gm[p] + 0.1651) < 1e-3 for p in Pp) and all(abs(Gm[p] - 0.0019) < 1e-3 for p in Pm)
    Xa, Xb = X[np.argsort(sig)], X[list(sig)]
    Xc = Xa if np.abs(Xa @ Xa.T - Gm).max() < 1e-8 else Xb
    assert np.abs(Xc @ Xc.T - Gm).max() < 1e-8
    return dict(X=X, G=G, Gm=Gm, S=S, GS=GS, Pp=Pp, Pm=Pm, E=g.energy(X), Xc=Xc)


def hull(c, R):
    lo = np.maximum(np.minimum(c["G"], c["Gm"]) - R, -1.0)
    hi = np.minimum(np.maximum(c["G"], c["Gm"]) + R, TOP)
    return lo, hi


def mid(c, R, B=0.12):
    lo, hi = hull(c, B)
    for p in c["Pp"] + c["Pm"]:
        q = p[::-1]
        lo[p] = lo[q] = c["GS"][p] - R
        hi[p] = hi[q] = c["GS"][p] + R
    return lo, hi


def near(c, R1, D, B):
    lo, hi = hull(c, B)
    for p in c["Pp"]:
        q = p[::-1]
        lo[p] = lo[q] = c["GS"][p] + R1
        hi[p] = hi[q] = c["G"][p] + D
    for p in c["Pm"]:
        q = p[::-1]
        lo[p] = lo[q] = c["G"][p] - D
        hi[p] = hi[q] = c["GS"][p] - R1
    return lo, hi


def orbslab(c, v, side, b_in, B):
    """All pairs of the orbit with value v in G* (and in the copy) outside the hull with radius b_in on the given side, and
    everything inside the hull with radius B.  Invariant under the 24 automorphisms, contains no copy; not a cell of the
    cover.  Meant as a cheap measurement of the gap on cells without a copy in which the swapped pairs are unrestricted;
    it gave nothing: these cells have no configuration at all, or least energies of 0.9 and more above E*."""
    lo, hi = hull(c, B)
    P = [(i, j) for i in range(N) for j in range(i + 1, N) if abs(c["G"][i, j] - v) < 2e-4]
    assert P and all(abs(c["Gm"][p] - v) < 2e-4 for p in P), "orbit must have the same value in both copies"
    for p in P:
        q = p[::-1]
        if side > 0:
            lo[p] = lo[q] = v + b_in
        else:
            hi[p] = hi[q] = v - b_in
    return lo, hi


def torn(c, R, R1, B, q):
    """Hull with radius B; the pair P+[0] at least R on the near side of its saddle value, the swapped pair q at most R1."""
    lo, hi = hull(c, B)
    p0 = c["Pp"][0]
    lo[p0] = lo[p0[::-1]] = c["GS"][p0] + R
    if q in c["Pp"]:
        hi[q] = hi[q[::-1]] = c["GS"][q] + R1
    else:
        assert q in c["Pm"]
        lo[q] = lo[q[::-1]] = c["GS"][q] - R1
    return lo, hi


def config(c, lo, hi, name, pen=0.0, note=""):
    pb = {f"{i},{j}": mk16.interval(lo[i, j], hi[i, j], TOP) for i in range(N) for j in range(i + 1, N)}
    cfg = dict(N=N, name=name, D=6, class_sizes=[1] * N, pair_bounds=pb, box_products=False, reference=c["E"],
               meta=dict(Estar=c["E"], centre="star", order=list(range(N)), pen=pen, note=note))
    if pen:
        G = c["G"]
        cfg["pair_extra"] = {f"{i},{j}": [-pen * G[i, j] ** 2, 2 * pen * G[i, j], -pen] for i in range(N) for j in range(i + 1, N)}
    return cfg


def valley(c):
    """Points of the steepest-descent path from the saddle to X* (as in pen16.py)."""
    X, S = c["X"], c["S"]
    U, _, Vt = np.linalg.svd(S.T @ X)
    S = S @ (U @ Vt)
    path = [S.copy()]
    Y = g.normalize(S + 1e-3 * (X - S))
    for it in range(4000):
        e, gr = g.energy_grad_flat(Y.ravel())
        Y = g.normalize(Y - 0.02 * gr.reshape(N, 3))
        if it % 40 == 0:
            path.append(Y.copy())
        if np.abs((Y @ Y.T - c["G"])[IU]).max() < 1e-4:
            break
    return path


def cons_pair(lo, hi):
    lo_v, hi_v = lo[IU], hi[IU]
    I, J = IU
    m = len(I)

    def cons(x):
        Xn = x.reshape(N, 3)
        Xn = Xn / np.linalg.norm(Xn, axis=1, keepdims=True)
        t = (Xn @ Xn.T)[IU]
        return np.concatenate([t - lo_v, hi_v - t])

    def jac(x):
        Xm = x.reshape(N, 3)
        nr = np.linalg.norm(Xm, axis=1, keepdims=True)
        Xn = Xm / nr
        t = (Xn @ Xn.T)[IU]
        Jm = np.zeros((m, N, 3))
        Jm[np.arange(m), I] = (Xn[J] - t[:, None] * Xn[I]) / nr[I]
        Jm[np.arange(m), J] = (Xn[I] - t[:, None] * Xn[J]) / nr[J]
        Jm = Jm.reshape(m, 3 * N)
        return np.vstack([Jm, -Jm])
    return cons, jac


def pen_cell_min(c, lo, hi, pen, starts, maxiter=300):
    """Least value of E - pen * sum (t - t*)^2 - E* over the cell found by SLSQP from the starts (an upper estimate)."""
    G0 = c["G"]
    cons, jac = cons_pair(lo, hi)

    def fun(x):
        e, gr = g.energy_grad_flat(x)
        Xm = x.reshape(N, 3)
        nr = np.linalg.norm(Xm, axis=1, keepdims=True)
        Xn = Xm / nr
        Gx = Xn @ Xn.T
        D = Gx - G0
        np.fill_diagonal(D, 0)
        gp = 2 * (D @ Xn - np.sum(D * Gx, axis=1, keepdims=True) * Xn) / nr
        return e - pen * float(np.sum(D[IU] ** 2)), gr - pen * gp.ravel()
    best, arg = np.inf, None
    for Y in starts:
        try:
            r = minimize(fun, Y.ravel(), jac=True, method="SLSQP", constraints=[dict(type="ineq", fun=cons, jac=jac)],
                         options=dict(maxiter=maxiter, ftol=1e-13))
        except Exception:
            continue
        if -min(cons(r.x).min(), 0) < 1e-7 and r.fun < best:
            best, arg = float(r.fun), g.normalize(r.x.reshape(N, 3))
    return best - c["E"], arg


if __name__ == "__main__":
    mode = sys.argv[1]
    c = setup()
    rng = np.random.default_rng(0)
    if mode == "make":
        out, kind = sys.argv[2], sys.argv[3]
        a = [float(x) for x in sys.argv[4:]]
        if kind == "hull":
            lo, hi = hull(c, a[0])
            cfg = config(c, lo, hi, f"hull-d{int(round(1000 * a[0])):03d}-D6", note="smallest box containing B(G*,r) and B(G_copy,r)")
        elif kind == "mid":
            # mid R [B=0.12]
            B = a[1] if len(a) > 1 else 0.12
            lo, hi = mid(c, a[0], B)
            cfg = config(c, lo, hi, f"mid-r{int(round(1000 * a[0])):03d}" + (f"-b{int(round(1000 * B)):03d}" if len(a) > 1 else "") + "-D6",
                         note=f"the 24 swapped pairs within r of their value at the saddle, the others in the hull of B(G*,{B}) and B(G_copy,{B})")
        elif kind == "near":
            R1, D, B = a[:3]
            pen = a[3] if len(a) > 3 else 0.0
            lo, hi = near(c, R1, D, B)
            name = f"near-r{int(round(1000 * R1)):03d}-d{int(round(1000 * D)):03d}-b{int(round(1000 * B)):03d}-D6" + (f"-c{int(round(1e4 * pen)):04d}" if pen else "")
            cfg = config(c, lo, hi, name, pen=pen, note="swapped pairs at least r1 on the side of G* of their saddle value and at most d beyond G*; "
                         "the other pairs in the hull of B(G*,b) and B(G_copy,b)")
        elif kind == "orbslab":
            # orbslab V SIDE B_IN B: all pairs of the orbit with value V outside the hull of radius B_IN, all pairs inside that of radius B
            v, side, b_in, B = a[0], int(a[1]), a[2], a[3]
            lo, hi = orbslab(c, v, side, b_in, B)
            name = f"orbslab-v{int(round(1000 * v)):+05d}{'p' if side > 0 else 'm'}-i{int(round(1000 * b_in)):03d}-b{int(round(1000 * B)):03d}-D6"
            cfg = config(c, lo, hi, name, note="all pairs of one orbit outside the hull with radius b_in, everything inside the hull with radius b")
        elif kind == "torn":
            # torn R R1 B I J: the pair P+[0] at least R on the near side, the swapped pair (I, J) not R1 on the near side
            R, R1, B = a[:3]
            q = (int(a[3]), int(a[4]))
            lo, hi = torn(c, R, R1, B, q)
            name = f"torn-r{int(round(1000 * R)):03d}-r{int(round(1000 * R1)):03d}-b{int(round(1000 * B)):03d}-q{q[0]:02d}_{q[1]:02d}-D6"
            cfg = config(c, lo, hi, name, note=f"hull of B(G*,b) and B(G_copy,b); pair {c['Pp'][0]} of P+ at least r on the side of G* of its saddle value, "
                         f"pair {q} at most r1 on the side of G* of its saddle value")
        else:
            raise SystemExit("unknown kind")
        os.makedirs(out, exist_ok=True)
        json.dump(cfg, open(os.path.join(out, cfg["name"] + ".json"), "w"), indent=1)
        print(cfg["name"])
    elif mode == "oracle" and sys.argv[2] == "orbslab":
        # oracle orbslab V SIDE B_IN B: least energy found in the cell
        v, side, b_in, B = float(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6])
        lo, hi = orbslab(c, v, side, b_in, B)
        path = valley(c)
        starts = [c["X"], c["Xc"], c["S"]] + path[1::max(1, len(path) // 6)] + [g.normalize(Z + s * rng.normal(size=(N, 3))) for Z in (c["X"], c["Xc"], c["S"]) for s in (0.03, 0.08, 0.15)]
        try:
            pool = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:8]]
            for Z in pool[1:]:
                d, pm = g.kabsch_match(c["X"], Z)
                starts.append(Z[pm])
        except Exception:
            pass
        Em, Xm = g.cell_min(lo, hi, starts, maxiter=300)
        print(f"orbslab v={v} side={side} b_in={b_in} b={B}: least energy - E* = " + (f"{Em - c['E']:+.5e}" if np.isfinite(Em) else "no configuration found") + f" ({len(starts)} starts)")
    elif mode == "oracle" and sys.argv[2] == "mid":
        # oracle mid R B: least energy found in the middle cell
        R, B = float(sys.argv[3]), float(sys.argv[4])
        lo, hi = mid(c, R, B)
        path = valley(c)
        inside = [Y for Y in path if np.all((Y @ Y.T)[IU] >= lo[IU] - 1e-9) and np.all((Y @ Y.T)[IU] <= hi[IU] + 1e-9)]
        inside.sort(key=lambda Y: g.energy(Y))
        starts = [c["S"]] + inside[:8] + [g.normalize(Z + s * rng.normal(size=(N, 3))) for Z in ([c["S"]] + inside[:2]) for s in (0.02, 0.05, 0.1)]
        Em, Xm = g.cell_min(lo, hi, starts, maxiter=300)
        print(f"mid r={R} b={B}: least energy - E* = {Em - c['E']:+.5e} ({len(starts)} starts)")
    elif mode == "oracle":
        R1, D, B, pen = (float(x) for x in sys.argv[3:7])
        lo, hi = near(c, R1, D, B)
        path = valley(c)
        inside = [Y for Y in path if np.all((Y @ Y.T)[IU] >= lo[IU] - 1e-9) and np.all((Y @ Y.T)[IU] <= hi[IU] + 1e-9)]
        inside.sort(key=lambda Y: -np.abs((Y @ Y.T - c["G"])[IU]).max())
        starts = [c["X"]] + inside[:8] + path[:6] + [g.normalize(c["X"] + s * rng.normal(size=(N, 3))) for s in (0.01, 0.02, 0.03, 0.05, 0.05, 0.08)]
        v, Y = pen_cell_min(c, lo, hi, pen, starts)
        dd = np.abs((Y @ Y.T - c["G"])[IU]).max() if Y is not None else float("nan")
        print(f"near r1={R1} d={D} b={B} c={pen}: least value of E_c - E* found = {v:+.3e} at sup-distance {dd:.4f} from G* ({len(starts)} starts)")
    elif mode == "torn":
        R, R1 = float(sys.argv[2]), float(sys.argv[3])
        B = float(sys.argv[4]) if len(sys.argv) > 4 else 0.12
        lo0, hi0 = hull(c, B)
        path = valley(c)
        p0 = c["Pp"][0]
        base = [c["X"], c["Xc"], c["S"]] + path[1::max(1, len(path) // 8)]
        starts0 = base + [g.normalize(Z + 0.03 * rng.normal(size=Z.shape)) for Z in (c["X"], c["S"], c["S"], c["Xc"])]
        vals = []
        for kind, P in (("P+", c["Pp"][1:]), ("P-", c["Pm"])):
            for q in P:
                lo, hi = torn(c, R, R1, B, q)
                Em, Xm = g.cell_min(lo, hi, starts0, maxiter=250)
                if np.isfinite(Em):
                    vals.append(Em - c["E"])
                print(f"torn cell: pair {p0} of P+ at least {R} on the near side, pair {q} of {kind} not {R1} on the near side: least energy - E* = "
                      + (f"{Em - c['E']:.5f}" if np.isfinite(Em) else "no configuration found"), flush=True)
        if vals:
            print(f"{len(vals)} cells with a configuration; smallest {min(vals):.5f}, median {np.median(vals):.5f}, largest {max(vals):.5f}")
    elif mode == "outside":
        # outside B [merged]: least energy on the slabs "one pair outside its interval of the hull with R = B" of the contact
        # cell of X* (theta = 0.40); with `merged` the 12 edges at 0.4725 are free in [-1, top] (the union of the cells of
        # all graphs obtained from the contact graph by deleting some of these edges).  One pair per orbit of T, both sides.
        B = float(sys.argv[2])
        merged = len(sys.argv) > 3 and sys.argv[3] == "merged"
        merged2 = len(sys.argv) > 3 and sys.argv[3] == "merged2"
        G = c["G"]
        A = G >= 0.40
        np.fill_diagonal(A, False)
        lo_c = np.where(A, 0.40, -1.0)
        hi_c = np.where(A, TOP, 0.40)
        lo_h, hi_h = hull(c, B)
        if merged:
            lo_c[np.abs(G - 0.4725) < 1e-3] = -1.0
        if merged2:
            # the 24 edges at 0.4725 or 0.5785 (one orbit of the 24 automorphisms) may fall to the lower end of the hull
            m2 = (np.abs(G - 0.4725) < 1e-3) | (np.abs(G - 0.5785) < 1e-3)
            lo_c[m2] = lo_h[m2]
        path = valley(c)
        base = [c["X"], c["Xc"], c["S"]] + path[1::max(1, len(path) // 6)]
        starts0 = base + [g.normalize(Z + s * rng.normal(size=Z.shape)) for Z in (c["X"], c["Xc"], c["S"]) for s in (0.03, 0.08)]
        try:
            pool = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:8]]
            for Z in pool[1:]:
                d, pm = g.kabsch_match(c["X"], Z)
                starts0.append(Z[pm])
        except Exception:
            pass
        vals = sorted(set(np.round(G[IU], 4)))
        res = []
        for v in vals:
            p = next((i, j) for i in range(N) for j in range(i + 1, N) if abs(G[i, j] - v) < 2e-4)
            for side in (+1, -1):
                lo, hi = lo_c.copy(), hi_c.copy()
                if side > 0:
                    lo[p] = lo[p[::-1]] = max(lo_c[p], hi_h[p])
                else:
                    hi[p] = hi[p[::-1]] = min(hi_c[p], lo_h[p])
                if lo[p] >= hi[p] - 1e-9:
                    continue
                Em, Xm = g.cell_min(lo, hi, starts0, maxiter=250)
                if np.isfinite(Em):
                    res.append(Em - c["E"])
                print(f"pair {p} (value {v:+.4f} in G*, {c['Gm'][p]:+.4f} in the copy) in [{lo[p]:+.4f}, {hi[p]:+.4f}]: least energy - E* = "
                      + (f"{Em - c['E']:.5f}" if np.isfinite(Em) else "no configuration found"), flush=True)
        if res:
            print(f"B = {B}{' merged' if merged else ''}{' merged2' if merged2 else ''}: {len(res)} slabs with a configuration; smallest {min(res):.5f}, median {np.median(res):.5f}, largest {max(res):.5f}")
    elif mode == "edge":
        # edge V [V ...]: least energy on the cell of the graph "contact graph of X* without one edge e at 0.4725", with e at most V
        G = c["G"]
        A = G >= 0.40
        np.fill_diagonal(A, False)
        e = next((i, j) for i in range(N) for j in range(i + 1, N) if abs(G[i, j] - 0.4725) < 1e-3)
        path = valley(c)
        starts0 = [c["X"], c["Xc"], c["S"]] + path[1::max(1, len(path) // 6)] + [g.normalize(Z + s * rng.normal(size=Z.shape)) for Z in (c["X"], c["Xc"]) for s in (0.03, 0.08)]
        pool = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:8]]
        for Z in pool[1:]:
            d, pm = g.kabsch_match(c["X"], Z)
            starts0.append(Z[pm])
        for V in (float(x) for x in sys.argv[2:]):
            lo = np.where(A, 0.40, -1.0)
            hi = np.where(A, TOP, 0.40)
            lo[e] = lo[e[::-1]] = -1.0
            hi[e] = hi[e[::-1]] = V
            Em, Xm = g.cell_min(lo, hi, starts0, maxiter=250)
            dd = np.abs((Xm @ Xm.T - G)[IU]).max() if Xm is not None else float("nan")
            print(f"contact graph of X* without the edge {e}, that pair at most {V}: least energy - E* = "
                  + (f"{Em - c['E']:.5f} at sup-distance {dd:.4f} from G*" if np.isfinite(Em) else "no configuration found"), flush=True)
