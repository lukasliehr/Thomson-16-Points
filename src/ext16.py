"""One step of the breadth-first enumeration, carried out for a parent pattern taken from X*: all one-point extensions.

Parent: the first K points of a breadth-first order of X* (root: a hub) with their contact graph; closed points: labelled
points all of whose neighbours in X* are labelled; current point v: the first labelled point with an unlabelled neighbour.
Extensions: a new point in contact with the set S of labelled points, v in S, S without closed points (2^(open-1) sets;
if there are more than MAX, a random sample that contains the sets realized by X*).
For every extension the program writes the cell (K + 1 labelled points, the other 15 - K one class; degree and two-point
degree as given) to CFGDIR and prints the least energy that constrained minimisation finds in the cell (starts: X* with each
of its unlabelled points in the role of the new point, perturbed copies, and the pool of stationary configurations in the
best matching labels).  The bounds are then solved with tby.py (run/tyq.sh), and `ext16.py table PREFIX` joins both.

usage: ext16.py make K CFGDIR PREFIX [MAX=64] [D=4] [zonal=12] [theta=0.40] [top=0.76]
       ext16.py table PREFIX RECDIR ORACLE.json
Floating point; evidence only.
"""
import sys, json, os, itertools
from fractions import Fraction as F
import numpy as np
import geo16 as g

N = 16


def frac(x, den=10000):
    return str(F(int(round(x * den)), den))


def make(K, cfgdir, prefix, MAX=64, D=4, zonal=12, theta=0.40, top=0.76):
    import mk16
    Xs, _ = g.load_candidate()
    Xs = g.relax(Xs)
    E0 = g.energy(Xs)
    G = Xs @ Xs.T
    A = g.contact(Xs, theta)
    root = int(np.argmax(A.sum(1)))
    order = mk16.bfs_order(A, root)
    lab = order[:K]
    closed = [i for i in lab if all((not A[i, w]) or (w in lab) for w in range(N))]
    opn = [i for i in lab if i not in closed]
    v = opn[0]
    rest = [w for w in range(N) if w not in lab]
    true_sets = {frozenset(i for i in lab if A[i, w]) for w in rest if A[v, w]}
    others = [i for i in opn if i != v]
    allS = [frozenset((v,) + c) for r in range(len(others) + 1) for c in itertools.combinations(others, r)]
    rng = np.random.default_rng(0)
    if len(allS) > MAX:
        pick = set(true_sets)
        idx = rng.permutation(len(allS))
        for i in idx:
            if len(pick) >= MAX:
                break
            pick.add(allS[i])
        allS = sorted(pick, key=lambda s: (len(s), sorted(s)))
    print(f"parent: K = {K}, labelled {lab}, closed {closed}, current point {v}, open {opn}; {2 ** len(others)} extensions, {len(allS)} taken; "
          f"realized by X*: {[sorted(s) for s in true_sets]}", flush=True)
    pool = [g.normalize(Z) for Z in np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)[:10]]
    out = {}
    for q, S in enumerate(allS):
        name = f"{prefix}-{q:03d}"
        k1 = K + 1
        pb = {}
        for a in range(K):
            for b in range(a + 1, K):
                pb[f"{a},{b}"] = [frac(theta), frac(top)] if A[lab[a], lab[b]] else [frac(-1), frac(theta)]
        for a in range(K):
            pb[f"{a},{K}"] = [frac(theta), frac(top)] if lab[a] in S else [frac(-1), frac(theta)]
        for a in range(k1):
            pb[f"{a},{k1}"] = [frac(-1), frac(top)]
        if N - k1 >= 2:
            pb[f"{k1},{k1}"] = [frac(-1), frac(top)]
        cfg = dict(N=N, name=name, D=D, class_sizes=[1] * k1 + [N - k1], pair_bounds=pb, box_products=False, reference=E0,
                   zonal=zonal, minor_deg=max(zonal, D), meta=dict(Estar=E0, parent=lab, S=sorted(S), true=S in true_sets, theta=theta, top=top))
        json.dump(cfg, open(os.path.join(cfgdir, name + ".json"), "w"), indent=1)
        # oracle
        lo, hi = -np.ones((N, N)), np.full((N, N), top)
        for a in range(k1):
            for b in range(a + 1, k1):
                l, h = (float(F(x)) for x in pb[f"{a},{b}"])
                lo[a, b] = lo[b, a] = l
                hi[a, b] = hi[b, a] = h
        starts = []
        for w in rest:
            perm = lab + [w] + [r for r in rest if r != w]
            starts.append(Xs[perm])
            starts.append(g.normalize(Xs[perm] + 0.03 * rng.normal(size=(N, 3))))
        base = starts[0]
        for Z in pool[1:6]:
            d, pm = g.kabsch_match(base, Z)
            starts.append(Z[pm])
        Em, Xm = g.cell_min(lo, hi, starts, maxiter=250)
        out[name] = dict(S=sorted(S), size=len(S), true=S in true_sets, oracle=(Em - E0) if np.isfinite(Em) else None)
        print(f"  {name}  |S| = {len(S)}  {'(realized by X*)' if S in true_sets else ''}  least energy found - E* = "
              + (f"{Em - E0:+.5f}" if np.isfinite(Em) else "no configuration found"), flush=True)
        json.dump(out, open(os.path.join(cfgdir, prefix + "-oracle.json"), "w"), indent=1)


def table(prefix, recdir, oracle):
    orc = json.load(open(oracle))
    rows = []
    for name, o in sorted(orc.items()):
        r = None
        for suf in ("-r.json", ".json"):
            p = os.path.join(recdir, name + suf)
            if os.path.exists(p) and os.path.getsize(p) > 0:
                try:
                    r = json.load(open(p))
                except Exception:
                    r = None
                break
        rows.append((name, o, r))
    done = [x for x in rows if x[2] is not None]
    exc = [x for x in done if x[2]["safe_minus_ref"] > 1e-4]
    alive = [x for x in done if x[1]["oracle"] is not None and x[1]["oracle"] <= max(-x[2]["safe_minus_ref"], 0) + 1e-9 and x[2]["safe_minus_ref"] <= 1e-4]
    phantom = [x for x in done if x[2]["safe_minus_ref"] <= 1e-4 and (x[1]["oracle"] is None)]
    gapped = [x for x in done if x[2]["safe_minus_ref"] <= 1e-4 and x[1]["oracle"] is not None and x[1]["oracle"] > 0.0 and x not in alive]
    print(f"{prefix}: {len(rows)} extensions, {len(done)} solved; excluded by the bound (corrected bound > E* + 1e-4): {len(exc)}; "
          f"not excluded: {len(done) - len(exc)}, of which no configuration found by the oracle: {len(phantom)}")
    for name, o, r in rows:
        if r is None:
            print(f"  {name} |S|={o['size']} oracle {o['oracle']}  (no record)")
            continue
        print(f"  {name} |S|={o['size']} {'X*' if o['true'] else '  '} oracle " + (f"{o['oracle']:+.4f}" if o['oracle'] is not None else "  none ")
              + f"  bound-E* {r['minus_ref']:+.4f} (corrected {r['safe_minus_ref']:+.4f})  {r['status']:12s} {r['solve_s']:6.0f}s")


if __name__ == "__main__":
    if sys.argv[1] == "make":
        K, cfgdir, prefix = int(sys.argv[2]), sys.argv[3], sys.argv[4]
        MAX = int(sys.argv[5]) if len(sys.argv) > 5 else 64
        D = int(sys.argv[6]) if len(sys.argv) > 6 else 4
        zonal = int(sys.argv[7]) if len(sys.argv) > 7 else 12
        make(K, cfgdir, prefix, MAX, D, zonal)
    else:
        table(sys.argv[2], sys.argv[3], sys.argv[4])
