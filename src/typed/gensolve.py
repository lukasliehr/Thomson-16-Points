"""Driver: general typed three-point SDP in the antipodal cap with cutting planes ([N] pilot).

Typings
  PR        : P (the selected min pair, 2 points), R (rest)                 -- N14 paper typing
  AB:<c1,c2,...> : poles A, B (1 point each) and R classes by rank of <A,r> (decreasing),
                   class sizes c1,c2,... summing to N-2.
"""
import sys, json, time, argparse
import numpy as np
from gentyped import GenModel, triples_by_pattern
from typed3 import gram3, energy
import ipm
import configs


def make_typing(spec, N, K, pb, rk=None, ri=None):
    """rk: largest Fourier mode kept in R-rooted blocks (-1: no R-rooted kernels = axial-only model);
    ri: cap on the Chebyshev/Gegenbauer index of R-type neighbours in R-rooted blocks."""
    if spec == "PR":
        names, counts, poles = ["P", "R"], [2, N - 2], [0]

        def nb(X, s, k):
            full = K - k + 1
            if X == 0 and s == 0:
                return min(full, 2)
            return full
        return names, counts, nb, dict(kind="PR")
    assert spec.startswith("AB:")
    cls = [int(v) for v in spec[3:].split(",")]
    assert sum(cls) == N - 2
    names = ["A", "B"] + [f"R{i+1}" for i in range(len(cls))]
    counts = [1, 1] + cls

    def nb(X, s, k):
        full = K - k + 1
        if X <= 1:                       # pole root
            if s == X:
                return 1 if k == 0 else 0
            if s <= 1:
                return min(full, 2)
            return full
        if rk is not None and k > rk:
            return 0
        if s <= 1:
            return min(full, pb)
        return full if ri is None else min(full, ri + 1)
    return names, counts, nb, dict(kind="AB", cls=cls)


def coarse_neighbours(X, s):
    """R-rooted blocks see all R classes as one neighbour type; pole-rooted blocks stay class-resolved."""
    if X >= 2 and s >= 2:
        return "R"
    return s


def candidate_types(spec, X):
    """X has poles first (index 0 = A = +e_z, 1 = B)."""
    N = len(X)
    if spec == "PR":
        return [0, 0] + [1] * (N - 2)
    cls = [int(v) for v in spec[3:].split(",")]
    h = X[2:] @ X[0]
    order = np.argsort(-h, kind="stable")
    types = [0, 1] + [None] * (N - 2)
    pos = 0
    for ci, c in enumerate(cls):
        for q in order[pos:pos + c]:
            types[2 + q] = 2 + ci
        pos += c
    # check no tie across class boundaries
    hs = h[order]
    b = np.cumsum(cls)[:-1]
    gaps = [hs[i - 1] - hs[i] for i in b]
    return types, min(gaps) if gaps else np.inf


class Domain:
    def __init__(self, info, dom, eta):
        self.info, self.dom, self.eta = info, dom, eta

    def role(self, t):
        if self.info["kind"] == "PR":
            return "P" if t == 0 else "R"
        return "A" if t == 0 else ("B" if t == 1 else "R")

    def dotrange(self, ta, tb):
        d = self.dom
        ra, rb = self.role(ta), self.role(tb)
        if ra != "R" and rb != "R":
            return (d.get("mlo", -1.0), d["mhi"])
        if ra != "R" or rb != "R":
            return (-d["c1"], d["t0"])
        return (d["rlo"], d["t0"])

    def ranges(self, pat):
        a, b, c = pat
        return self.dotrange(a, b), self.dotrange(a, c), self.dotrange(b, c)

    def canon(self, pat, p):
        a, b, c = pat
        p = p.copy()
        if a == b == c:
            p = np.sort(p, axis=1)
        elif a == b:
            sw = p[:, 1] > p[:, 2]
            p[sw, 1], p[sw, 2] = p[sw, 2].copy(), p[sw, 1].copy()
        elif b == c:
            sw = p[:, 0] > p[:, 1]
            p[sw, 0], p[sw, 1] = p[sw, 1].copy(), p[sw, 0].copy()
        return p

    def inside(self, pat, p, gtol=1e-12):
        a, b, c = pat
        u, v, t = p[:, 0], p[:, 1], p[:, 2]
        ok = gram3(u, v, t) >= -gtol
        for (lo, hi), z in zip(self.ranges(pat), (u, v, t)):
            ok &= (z >= lo - 1e-12) & (z <= hi + 1e-12)
        ra, rb, rc = self.role(a), self.role(b), self.role(c)
        if ra != "R" and rb != "R":            # both poles in the triple: u is the min inner product
            ok &= (v >= u - 1e-12) & (t >= u - 1e-12)
        if self.info["kind"] == "AB" and rb == "R" and rc == "R" and b != c:
            if ra == "A":                       # rank order of heights w.r.t. A : class b above class c
                ok &= (u >= v - 1e-12)
            elif ra == "B":                     # <B,r_b> <= <B,r_c> + 2 eta
                ok &= (u <= v + 2 * self.eta + 1e-12)
        # canonical representative for equal types
        if a == b == c:
            ok &= (u <= v + 1e-15) & (v <= t + 1e-15)
        elif a == b:
            ok &= (v <= t + 1e-15)
        elif b == c:
            ok &= (u <= v + 1e-15)
        return ok

    def _raw(self, pat, A, B, W):
        """two coordinates + dihedral parameter -> (u,v,t); choose the pair of coordinates."""
        (ulo, uhi), (vlo, vhi), (tlo, thi) = self.ranges(pat)
        a_ = ulo + (uhi - ulo) * A
        b_ = vlo + (vhi - vlo) * B
        c_ = a_ * b_ + W * np.sqrt(np.maximum(0, (1 - a_ * a_) * (1 - b_ * b_)))
        return np.stack([a_, b_, c_], axis=1)

    def grid(self, pat, n, nw):
        g = 0.5 - 0.5 * np.cos(np.pi * (np.arange(n) + 0.5) / n)
        g = np.concatenate([[0.0], g, [1.0]])
        w = np.cos(np.pi * np.arange(nw) / (nw - 1))
        A, B, W = np.meshgrid(g, g, w, indexing="ij")
        p = self.canon(pat, self._raw(pat, A.ravel(), B.ravel(), W.ravel()))
        p = p[self.inside(pat, p)]
        return np.unique(np.round(p, 12), axis=0)

    def rand(self, pat, n, rng):
        W = np.cos(rng.uniform(0, np.pi, n))
        edge = rng.random(n) < 0.15
        W[edge] = np.sign(W[edge])
        p = self.canon(pat, self._raw(pat, rng.random(n), rng.random(n), W))
        return p[self.inside(pat, p)]


def build_groups(model, S):
    groups = []
    for pat, _ in model.patterns:
        pts = S[pat]
        if len(pts) == 0:
            continue
        cols, vals, const = model.rows(pat, pts[:, 0], pts[:, 1], pts[:, 2])
        groups.append((cols, vals, const))
    return groups


def evaluate(model, x, pat, pts, chunk=4000):
    out = np.empty(len(pts))
    for i in range(0, len(pts), chunk):
        p = pts[i:i + chunk]
        cols, vals, const = model.rows(pat, p[:, 0], p[:, 1], p[:, 2])
        out[i:i + chunk] = vals @ x[cols] + const
    return out


def run(args):
    rng = np.random.default_rng(args.seed)
    if args.case == "N14":
        N, X, Estar = 14, configs.config14(), configs.E14
    elif args.case == "CAND":                       # Extrapolation: candidate file with the pole pair first (X[0] = e_z)
        z = np.load(args.cand)
        X, Estar = z["X"], float(z["E"])
        N = len(X)
    else:
        N, X, Estar = 22, configs.config22(configs.refine22()), configs.E22
    names, counts, nb, info = make_typing(args.typing, N, args.K, args.pb,
                                          rk=None if args.rk < -1 else args.rk, ri=None if args.ri < 0 else args.ri)
    npole = 1 if info["kind"] == "PR" else 2
    Jfull = args.J if args.J > 0 else 2 * args.K
    model = GenModel(names, counts, args.K, nb, J=Jfull,
                     Jfun=lambda a, b: (2 if (a < npole and b < npole) else Jfull),
                     Jf=(args.Jf if args.Jf >= 0 else None),
                     ngroup=(coarse_neighbours if (args.coarse and info["kind"] == "AB") else None),
                     nq=args.nq, naz=args.naz)
    dom = dict(t0=args.t0, c1=args.c1, mhi=args.mhi, rlo=args.rlo, mlo=args.mlo)
    D = Domain(info, dom, np.sqrt(2 + 2 * args.mhi))
    ct = candidate_types(args.typing, X)
    if args.typing != "PR":
        ct, gapc = ct
        print("candidate class gap", gapc)
    nodes = triples_by_pattern(model, X, ct)
    print(f"case={args.case} typing={args.typing} types={list(zip(names, counts))} K={args.K} nvar={model.nvar} "
          f"npat={len(model.patterns)} nblocks={len(model.blist)} maxblock={max(b[3] for b in model.blist)}", flush=True)
    S, nnode = {}, 0
    for pat, cnt in model.patterns:
        g = D.grid(pat, args.n, args.nw)
        nd = np.unique(np.round(D.canon(pat, nodes[pat]), 12), axis=0) if len(nodes[pat]) else np.zeros((0, 3))
        if len(nd):
            ins = D.inside(pat, nd, gtol=1e-9)
            if not ins.all() and args.mlo <= -1.0:
                print("  WARNING: candidate nodes outside domain", pat, int((~ins).sum()), flush=True)
            nd = nd[ins]
        nnode += len(nd)
        if args.local > 0:
            # local-sharpness test: only the candidate nodes and small clusters around them
            cl = [nd]
            if len(nd):
                dirs = rng.normal(size=(args.local, 3))
                dirs /= np.linalg.norm(dirs, axis=1)[:, None]
                for rad in (1e-3, 3e-3, 1e-2, 3e-2):
                    q = (nd[:, None, :] + rad * dirs[None, :, :]).reshape(-1, 3)
                    q = D.canon(pat, q)
                    cl.append(q[D.inside(pat, q)])
            S[pat] = np.vstack(cl) if args.localgrid == 0 else np.vstack(cl + [g])
        else:
            S[pat] = np.vstack([g, nd])
    print(f"  initial rows {sum(len(v) for v in S.values())}, candidate nodes {nnode}", flush=True)
    blocks = [(o, s) for (_, _, o, s) in model.blist]
    hist, x = [], None
    for it in range(args.rounds):
        t = time.time()
        groups = build_groups(model, S)
        npat_groups = len(groups)
        if args.fbox > 0 and model.Jf is not None:
            # box |coefficient| <= fbox on the force multipliers (keeps the optimal set bounded)
            fc = np.arange(min(model.foff.values()), model.nscal)
            eye = np.eye(len(fc))
            groups.append((fc, np.vstack([-eye, eye]), np.full(2 * len(fc), args.fbox)))
        if args.gcap > 0 and (args.nq > 0 or args.naz > 0):
            # trace cap on every stability multiplier block (bounded optimal set)
            for (Xr, k, off, size) in model.blist:
                if k < 0:
                    dg = off + np.array([j * (j + 3) // 2 for j in range(size)])
                    groups.append((dg, -np.ones((1, size)), np.array([args.gcap])))
        cobj = model.obj.copy()
        if args.epstr > 0:                       # trace penalty: bounded, better-conditioned optimal set
            for off, size in blocks:
                cobj[off:off + size * (size + 1) // 2] -= args.epstr * ipm.svec(np.eye(size))
        P = ipm.LMI(model.nvar, cobj, groups, blocks)
        tb = time.time() - t
        # strictly feasible start: F = rho*I, shares 0, pattern constants below the smallest slack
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
            r = ddwrap.solve(P, x0, mu0=args.mu0, maxit=args.maxit, threads=args.dd, mustop=args.mustop,
                             verbose=args.verbose > 0, log=args.out + ".ddlog")
        else:
            r = ipm.solve(P, tol=args.tol, maxit=args.maxit, verbose=args.verbose > 0, x0=x0, mu0=args.mu0)
        x = r["x"]
        mins, nadd = {}, 0
        for pat, _ in model.patterns:
            pts = D.rand(pat, args.nrand, rng)
            if len(pts) == 0:
                continue
            vals = evaluate(model, x, pat, pts)
            mins[pat] = float(vals.min())
            bad = np.where(vals < -args.tolneg)[0]
            bad = bad[np.argsort(vals[bad])][:args.maxadd]
            if len(bad):
                S[pat] = np.vstack([S[pat], pts[bad]])
                nadd += len(bad)
        etrue = float(model.obj @ x)
        rec = dict(round=it, rows=sum(len(g[2]) for g in groups[:npat_groups]), e=etrue, dual=r["dobj"] + (etrue - r["pobj"]), gap=Estar - etrue, status=r["status"],
                   iters=r["iters"], pres=r["pres"], dres=r["dres"], mu=r["mu"], solve_s=r["time"], build_s=tb,
                   worst=min(mins.values()), nadd=nadd)
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        np.save(args.out + ".x.npy", x)
        if nadd == 0 or args.local > 0:
            break
    lam = {}
    for pat, _ in model.patterns:
        if len(nodes[pat]):
            v = evaluate(model, x, pat, D.canon(pat, nodes[pat]))
            lam["-".join(names[q] for q in pat)] = [float(v.sum()), float(v.min()), float(v.max()), len(v)]
    tot = sum(v[0] for v in lam.values())
    json.dump(dict(args=vars(args), Estar=Estar, hist=hist, cand_slack=lam, cand_slack_total=tot),
              open(args.out + ".json", "w"), indent=1)
    np.savez(args.out + ".samples.npz", **{"_".join(map(str, p)): v for p, v in S.items()})
    print("FINAL", json.dumps(dict(e=hist[-1]["e"], gap=hist[-1]["gap"], cand_slack_total=tot)), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--case", default="N14")
    ap.add_argument("--cand", default="", help="npz with X (pole pair first) and E, for --case CAND")
    ap.add_argument("--typing", default="PR")
    ap.add_argument("--K", type=int, default=6)
    ap.add_argument("--J", type=int, default=0)
    ap.add_argument("--nq", type=int, default=0, help="meridional stability block: radial basis size per neighbour type [MIN scope]")
    ap.add_argument("--naz", type=int, default=0, help="azimuthal stability block: radial basis size per neighbour type [MIN scope]")
    ap.add_argument("--gcap", type=float, default=100.0, help="trace cap on stability multiplier blocks")
    ap.add_argument("--fbox", type=float, default=0.0, help="box bound on force-multiplier coefficients (0 = none)")
    ap.add_argument("--Jf", type=int, default=-1, help="degree of stationarity (force) multipliers; -1 = none [MIN scope]")
    ap.add_argument("--coarse", type=int, default=0, help="1: R-rooted kernels use a single neighbour type R (root-fine, neighbour-coarse)")
    ap.add_argument("--pb", type=int, default=3)
    ap.add_argument("--rk", type=int, default=-2, help="max Fourier mode of R-rooted blocks (-1 none, -2 all)")
    ap.add_argument("--ri", type=int, default=-1, help="max polynomial index of R neighbours in R-rooted blocks")
    ap.add_argument("--t0", type=float, default=0.8)
    ap.add_argument("--c1", type=float, default=0.9416)
    ap.add_argument("--mhi", type=float, default=-0.99)
    ap.add_argument("--rlo", type=float, default=-1.0)
    ap.add_argument("--mlo", type=float, default=-1.0, help="slab lower end for the pole-pair inner product")
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument("--nw", type=int, default=7)
    ap.add_argument("--rounds", type=int, default=10)
    ap.add_argument("--nrand", type=int, default=20000)
    ap.add_argument("--tolneg", type=float, default=1e-8)
    ap.add_argument("--maxadd", type=int, default=300)
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--maxit", type=int, default=120)
    ap.add_argument("--epstr", type=float, default=0.0)
    ap.add_argument("--dd", type=int, default=0, help="use the double-double solver with this many threads")
    ap.add_argument("--mustop", type=float, default=1e-20)
    ap.add_argument("--local", type=int, default=0)
    ap.add_argument("--localgrid", type=int, default=0)
    ap.add_argument("--rho", type=float, default=0.01)
    ap.add_argument("--mu0", type=float, default=1e3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--verbose", type=int, default=0)
    ap.add_argument("--out", default="run")
    run(ap.parse_args())
