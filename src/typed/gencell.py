"""Typed three-point bound on a cell given by classes and one interval per pair of classes (sampled, cutting planes).
Floating point; evidence only.  The model is gentyped.GenModel (conventions of the paper for 14 points); the sphere and the
potential are chosen by EXTRAP_DIM / EXTRAP_S (see typed3.py).

A cell: every point has a class; the inner product of two points of the classes a, b lies in the interval I_ab.
No other constraint is used (besides the Gram determinant of three points), as in the "claims" of the proof for S^3, N = 9.

usage: gencell.py --cand CASE.npz --types 0,0,1,1,2,2,2 --iv "0-0:-1,-0.99;1-1:-1,-0.99;0-1:-0.3,0.3;0-2:-0.6,0.37;1-2:-0.6,0.37;2-2:-0.99,0.37"
                  --K 8 [--dd THREADS] [--rounds 8] --out NAME
The candidate (X, E in CASE.npz) is used for the reference energy and, if it lies in the cell, for the node rows.
"""
import sys, json, time, argparse
import numpy as np
from gentyped import GenModel, triples_by_pattern
from typed3 import gram3
import ipm


def parse_iv(spec):
    iv = {}
    for part in spec.split(";"):
        key, rng = part.split(":")
        a, b = (int(x) for x in key.split("-"))
        lo, hi = (float(x) for x in rng.split(","))
        iv[(min(a, b), max(a, b))] = (lo, hi)
    return iv


class Cell:
    def __init__(self, iv):
        self.iv = iv

    def ranges(self, pat):
        a, b, c = pat
        return self.iv[(a, b)], self.iv[(a, c)], self.iv[(b, c)]

    def canon(self, pat, p):
        a, b, c = pat
        p = p.copy()
        if a == b == c:
            p = np.sort(p, axis=1)
        elif a == b:                       # x, y of the same class: swap -> (u, t, v)
            sw = p[:, 1] > p[:, 2]
            p[sw, 1], p[sw, 2] = p[sw, 2].copy(), p[sw, 1].copy()
        elif b == c:                       # y, z of the same class: swap -> (v, u, t)
            sw = p[:, 0] > p[:, 1]
            p[sw, 0], p[sw, 1] = p[sw, 1].copy(), p[sw, 0].copy()
        return p

    def inside(self, pat, p, gtol=1e-12):
        u, v, t = p[:, 0], p[:, 1], p[:, 2]
        ok = gram3(u, v, t) >= -gtol
        for (lo, hi), z in zip(self.ranges(pat), (u, v, t)):
            ok &= (z >= lo - 1e-12) & (z <= hi + 1e-12)
        return ok

    def _raw(self, pat, A, B, W, which):
        r = self.ranges(pat)
        # two of the three coordinates on their intervals, the third from the dihedral parameter W
        i, j, k = which
        x = r[i][0] + (r[i][1] - r[i][0]) * A
        y = r[j][0] + (r[j][1] - r[j][0]) * B
        z = x * y + W * np.sqrt(np.maximum(0, (1 - x * x) * (1 - y * y)))
        out = np.empty((len(x), 3))
        out[:, i], out[:, j], out[:, k] = x, y, z
        return out

    def grid(self, pat, n, nw):
        g = np.concatenate([[0.0], 0.5 - 0.5 * np.cos(np.pi * (np.arange(n) + 0.5) / n), [1.0]])
        w = np.cos(np.pi * np.arange(nw) / (nw - 1))
        A, B, W = (z.ravel() for z in np.meshgrid(g, g, w, indexing="ij"))
        pts = [self._raw(pat, A, B, W, wh) for wh in ((0, 1, 2), (0, 2, 1), (1, 2, 0))]
        p = self.canon(pat, np.vstack(pts))
        p = p[self.inside(pat, p)]
        return np.unique(np.round(p, 12), axis=0)

    def rand(self, pat, n, rng):
        out = []
        for wh in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            W = np.cos(rng.uniform(0, np.pi, n // 3))
            edge = rng.random(n // 3) < 0.15
            W[edge] = np.sign(W[edge])
            out.append(self._raw(pat, rng.random(n // 3), rng.random(n // 3), W, wh))
        p = self.canon(pat, np.vstack(out))
        return p[self.inside(pat, p)]


def evaluate(model, x, pat, pts, chunk=4000):
    out = np.empty(len(pts))
    for i in range(0, len(pts), chunk):
        p = pts[i:i + chunk]
        cols, vals, const = model.rows(pat, p[:, 0], p[:, 1], p[:, 2])
        out[i:i + chunk] = vals @ x[cols] + const
    return out


def run(args):
    rng = np.random.default_rng(args.seed)
    z = np.load(args.cand)
    X, Estar = z["X"], float(z["E"])
    types = [int(t) for t in args.types.split(",")]
    N, T = len(types), max(types) + 1
    assert len(X) == N
    counts = [types.count(t) for t in range(T)]
    names = [f"C{t}" for t in range(T)]
    iv = parse_iv(args.iv)
    K = args.K

    def nb(Xr, s, k):
        full = K - k + 1
        if s == Xr:
            if counts[Xr] == 1:
                return 0
            if counts[Xr] == 2:
                return min(full, args.pb)
        return full

    def Jfun(a, b):
        return 2 if (a == b and counts[a] == 2) else (args.J if args.J > 0 else 2 * K)

    model = GenModel(names, counts, K, nb, J=(args.J if args.J > 0 else 2 * K), Jfun=Jfun)
    cell = Cell(iv)
    nodes = triples_by_pattern(model, X, types)
    print(f"cell: counts={counts} K={K} nvar={model.nvar} npat={len(model.patterns)} nblocks={len(model.blist)} "
          f"maxblock={max(b[3] for b in model.blist)} E*={Estar:.9f}", flush=True)
    S, nnode, nout = {}, 0, 0
    for pat, cnt in model.patterns:
        g = cell.grid(pat, args.n, args.nw)
        nd = np.unique(np.round(cell.canon(pat, nodes[pat]), 12), axis=0) if len(nodes[pat]) else np.zeros((0, 3))
        if len(nd):
            ins = cell.inside(pat, nd, gtol=1e-9)
            nout += int((~ins).sum())
            nd = nd[ins]
        nnode += len(nd)
        S[pat] = np.vstack([g, nd]) if len(nd) else g
    print(f"  initial rows {sum(len(v) for v in S.values())}; candidate triple types inside the cell: {nnode}, outside: {nout}"
          + ("  (the candidate is NOT in this cell)" if nout else "  (the candidate lies in this cell)"), flush=True)
    blocks = [(o, s) for (_, _, o, s) in model.blist]
    hist, x = [], None
    for it in range(args.rounds):
        t0 = time.time()
        groups = []
        for pat, _ in model.patterns:
            pts = S[pat]
            if len(pts):
                groups.append(model.rows(pat, pts[:, 0], pts[:, 1], pts[:, 2]))
        P = ipm.LMI(model.nvar, model.obj.copy(), groups, blocks)
        x0 = np.zeros(model.nvar)
        for off, size in blocks:
            x0[off:off + size * (size + 1) // 2] = ipm.svec(args.rho * np.eye(size))
        gi = 0
        for pat, _ in model.patterns:
            if len(S[pat]) == 0:
                continue
            cols, vals, const = groups[gi]
            gi += 1
            x0[model.pidx[pat]] = float((vals @ x0[cols] + const).min()) - 1.0
        if args.dd > 0:
            import ddwrap
            r = ddwrap.solve(P, x0, mu0=args.mu0, maxit=args.maxit, threads=args.dd, mustop=args.mustop, log=args.out + ".ddlog")
        else:
            r = ipm.solve(P, tol=args.tol, maxit=args.maxit, x0=x0, mu0=args.mu0)
        x = r["x"]
        mins, nadd = {}, 0
        for pat, _ in model.patterns:
            pts = cell.rand(pat, args.nrand, rng)
            if len(pts) == 0:
                continue
            vals = evaluate(model, x, pat, pts)
            mins[pat] = float(vals.min())
            bad = np.where(vals < -args.tolneg)[0]
            bad = bad[np.argsort(vals[bad])][:args.maxadd]
            if len(bad):
                S[pat] = np.vstack([S[pat], pts[bad]])
                nadd += len(bad)
        e = float(model.obj @ x)
        rec = dict(round=it, rows=sum(len(g[2]) for g in groups), e=e, gap=Estar - e, status=r["status"], iters=r["iters"],
                   pres=r["pres"], dres=r["dres"], mu=r["mu"], solve_s=r["time"], build_s=time.time() - t0 - r["time"],
                   worst=min(mins.values()), nadd=nadd)
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        np.save(args.out + ".x.npy", x)
        if nadd == 0:
            break
    json.dump(dict(args=vars(args), Estar=Estar, hist=hist), open(args.out + ".json", "w"), indent=1)
    print("FINAL", json.dumps(dict(e=hist[-1]["e"], gap=hist[-1]["gap"], worst=hist[-1]["worst"])), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cand", required=True)
    ap.add_argument("--types", required=True)
    ap.add_argument("--iv", required=True)
    ap.add_argument("--K", type=int, default=6)
    ap.add_argument("--J", type=int, default=0)
    ap.add_argument("--pb", type=int, default=2, help="basis size for the own class of a root of a class of two points")
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument("--nw", type=int, default=7)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--nrand", type=int, default=60000)
    ap.add_argument("--tolneg", type=float, default=1e-8)
    ap.add_argument("--maxadd", type=int, default=600)
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--maxit", type=int, default=150)
    ap.add_argument("--dd", type=int, default=0)
    ap.add_argument("--mustop", type=float, default=1e-20)
    ap.add_argument("--rho", type=float, default=0.01)
    ap.add_argument("--mu0", type=float, default=1e3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default="cell")
    run(ap.parse_args())
