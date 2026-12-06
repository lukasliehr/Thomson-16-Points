"""Typed three-point bound of tb2.py / tbx.py with "variance blocks" for classes of several points.
Floating point search layer: the result is a number, not a proof.

    python tby.py CONFIG.json [--solver clarabel|sdpa] [--save OUT.npz] [--over KEY=JSON] > record.json
    python tby.py selftest

New key of the configuration:   "var_blocks": true

Why.  In the model of tb2.py a class b with m >= 2 points enters the rooted forms only through the sums
    w = sum_{y in b} phi(y) zeta(y)^k        (phi: features of the inner product with the root, zeta: tangent direction),
and the form  w* F w >= 0  is what the bound uses.  For distinct points one also has, for every PSD matrix V,

    sum_{y in b} (c_y - c_mean)* V (c_y - c_mean) >= 0,        c_y = phi(y) zeta(y)^k,   c_mean = (1/m) sum_y c_y,

that is   (1 - 1/m) sum_y c_y* V c_y  -  (1/m) sum_{y != z} c_y* V c_z  >= 0.
The first sum is a sum over pairs (root, y), the second a sum over triples (root, y, z): the same two places where F
enters, with the factors (1 - 1/m) and -1/m.  If every point of the class b is made a class of its own with the same
intervals, the relaxation is invariant under the permutations of these points, its rooted matrices can be taken
invariant, and an invariant matrix [[A, B, ...], [B, A, ...], ...] is PSD iff A + (m - 1) B and A - B are PSD.  tb2.py has
the first condition only (F = B); V supplies the second (V = A - B).  So with "var_blocks" the bound of a cell with a
class of free points equals the bound of the same cell with every point labelled, at the cost of the class model.
(Features of other classes and the constant feature are invariant and belong to the first block only.)
Measured (N = 16, 8 labelled points, 8 free): no gain at all (-0.826196 against -0.826198).

Second new key:   "zonal": L   (with "minor_deg": Dm >= L in the model of tb2.py)

Two-point terms.  For PSD matrices C^(n) over the classes (n = 1..L) and Legendre polynomials P_n,
    sum_{x, y} C^(n)[cl x, cl y] P_n(x.y) >= 0      (addition theorem; the sum includes x = y),
so   sum_pairs 2 C^(n)[a, b] P_n(t)  >=  - sum_x C^(n)[cl x, cl x].
The pair polynomial that has to stay below the potential becomes  K_ab = H_ab + 2 sum_n C^(n)[a, b] P_n,  the bound loses
sum_n sum_x C^(n)[cl x, cl x], and nothing else changes (H_ab is still what the triple identities distribute).  The rooted
forms of tb2.py contain these terms only up to degree D/2 (features of degree D/2 - k), and only for the N - 1 points
other than the root; the Delsarte-Yudin bound of degree 24 for 16 points (E* - 0.0885) is NOT implied by the model of
degree 6, whose value for a cell with 8 free points is E* - 0.83.  With the PSD variable Ct[a, b] = sqrt(m_a m_b) C[a, b]
(m = class sizes) the condition is Ct PSD and the loss is trace Ct.
"""
import argparse
import itertools
import json
import os
import resource
import sys
import time

import numpy as np
import scipy.sparse as sp

import tb2
import tbx
from tb2 import qk, svec_rows


class ModelY(tbx.ModelX):
    def _extend(self):
        super()._extend()
        self._variance()
        self._zonal()

    def _variance(self):
        self.vblk = {}
        if not self.cfg.get("var_blocks"):
            return
        D, d = self.D, self.d
        np0 = self.npsd
        acc = ([], [], [])
        # blocks
        for a in range(self.C):
            for b in range(self.C):
                m = self.sizes[b] - (a == b)
                if m < 2:
                    continue
                for k in range(d + 1):
                    blk = self.Fblk[a][k]
                    if blk is None:
                        continue
                    idx = [q for q, (bb, i) in enumerate(blk["feats"]) if bb == b]
                    if not idx:
                        continue
                    nb = dict(name=f"V_{a}_{b}_{k}", n=len(idx), off=self.npsd, kind="var", root=a, cls=b, k=k, idx=idx, m=m)
                    self.psd.append(nb)
                    self.psd_by[nb["name"]] = nb
                    self.npsd += len(idx) * (len(idx) + 1) // 2
                    self.vblk[(a, b, k)] = nb
        if not self.vblk:
            return
        # link equations (pairs root - y): + (1 - 1/m) (1 - w^2)^k phi V phi
        for a, b in self.edges:
            lo, hi = self.bounds[(a, b)]
            off = self.eq_by[f"L_{a}_{b}"]["off"]
            w = (lo + hi) / 2 + (hi - lo) / 2 * self.xs
            for root, other in ((a, b), (b, a)):
                for k in range(d + 1):
                    nb = self.vblk.get((root, other, k))
                    if nb is None:
                        continue
                    f = self.phi(root, other, k, w)[:, nb["idx"]]
                    Cm = ((1 - w * w) ** k)[:, None, None] * f[:, :, None] * f[:, None, :]
                    self._add_dense(acc, off, nb["off"], (1.0 - 1.0 / nb["m"]) * (self.P1 @ svec_rows(Cm)))
        # triple identities (root, y, z with y, z in the same class): - (1/m) 2 phi(y) V phi(z) Q_k
        for tr in self.triples:
            a, b, c = tr
            J = self.tinfo[tr]["J"]
            off = self.eq_by["T_" + "_".join(map(str, tr))]["off"]
            U, V, W = [(lo + hi) / 2 + (hi - lo) / 2 * x for x, (lo, hi) in zip(self.X3, J)]
            for root, e1, e2, A1, A2, A3 in ((a, b, c, U, V, W), (b, a, c, U, W, V), (c, a, b, V, W, U)):
                if e1 != e2:
                    continue
                Q = None
                for k in range(d + 1):
                    nb = self.vblk.get((root, e1, k))
                    if nb is None:
                        continue
                    if Q is None:
                        Q = qk(d, A1, A2, A3)
                    f1 = self.phi(root, e1, k, A1)[:, nb["idx"]]
                    f2 = self.phi(root, e2, k, A2)[:, nb["idx"]]
                    R = svec_rows(Q[k][:, None, None] * f1[:, :, None] * f2[:, None, :])
                    Cf = -(2.0 / nb["m"]) * (self.P3 @ R)
                    r, cc = np.nonzero(np.abs(Cf) > 1e-13)
                    self._add(acc, off + r, nb["off"] + cc, Cf[r, cc])
        npn = self.npsd - np0
        Bn = sp.csr_matrix((np.concatenate(acc[2]), (np.concatenate(acc[0]), np.concatenate(acc[1]) - np0)), shape=(self.neq, npn))
        self.BP = sp.hstack([self.BP, Bn], format="csr")
        self.cpsd = np.concatenate([self.cpsd, np.zeros(npn)])

    def _zonal(self):
        """Two-point terms of degree 1..L: PSD blocks Z_n over the classes; columns in the minorant identities."""
        self.zblk = {}
        L = int(self.cfg.get("zonal", 0))
        if not L:
            return
        import tp
        assert L <= self.Dm, "zonal degree above minor_deg"
        C = self.C
        np0 = self.npsd
        acc = ([], [], [])
        obj = {}
        nr = 2 * self.Dm + 2
        xi = np.cos((np.arange(nr) + 0.5) * np.pi / nr)
        Tn = tb2.cheb(nr - 1, xi) * (np.where(np.arange(nr) == 0, 1.0, 2.0) / nr)[:, None]
        for n in range(1, L + 1):
            nb = dict(name=f"Z_{n}", n=C, off=self.npsd, kind="zonal", deg=n)
            self.psd.append(nb)
            self.psd_by[nb["name"]] = nb
            self.npsd += C * (C + 1) // 2
            self.zblk[n] = nb
            for a in range(C):
                obj[nb["off"] + a * (a + 1) // 2 + a] = -1.0
        for (a, b) in self.edges:
            eq = self.eq_by[f"M_{a}_{b}"]
            slo, shi = eq["sbox"]
            sv = (slo + shi) / 2 + (shi - slo) / 2 * xi
            P = tp.gegen_norm(1 - sv * sv / 2, L, 3)                     # Legendre P_0..P_L at t = 1 - s^2/2
            coef = 2.0 / self.sizes[a] if a == b else np.sqrt(2.0) / np.sqrt(self.sizes[a] * self.sizes[b])
            for n in range(1, L + 1):
                col = self.zblk[n]["off"] + b * (b + 1) // 2 + a
                v = Tn @ (sv * coef * P[n])
                self._add(acc, eq["off"] + np.arange(nr), col, v)
        npn = self.npsd - np0
        Bn = sp.csr_matrix((np.concatenate(acc[2]), (np.concatenate(acc[0]), np.concatenate(acc[1]) - np0)), shape=(self.neq, npn))
        self.BP = sp.hstack([self.BP, Bn], format="csr")
        cp = np.zeros(npn)
        for k, v in obj.items():
            cp[k - np0] = v
        self.cpsd = np.concatenate([self.cpsd, cp])

    def zonal_pair(self, mats, a, b, t):
        """2 sum_n C^(n)[a, b] P_n(t): the part of the pair polynomial K_ab that comes from the two-point terms."""
        import tp
        L = len(self.zblk)
        if not L:
            return np.zeros(len(t))
        P = tp.gegen_norm(np.asarray(t, float), L, 3)
        out = np.zeros(len(t))
        for n, nb in self.zblk.items():
            out += 2.0 * mats[nb["name"]][a, b] / np.sqrt(self.sizes[a] * self.sizes[b]) * P[n]
        return out

    def varforms(self, mats, X, cls):
        """Direct value of the sum of all variance terms at a configuration (for the self-test)."""
        N = len(X)
        tot = 0.0
        for x in range(N):
            a = cls[x]
            e1 = np.cross(X[x], [1.0, 0.3, -0.2]); e1 /= np.linalg.norm(e1)
            e2 = np.cross(X[x], e1)
            for (ra, b, k), nb in self.vblk.items():
                if ra != a:
                    continue
                ys = [y for y in range(N) if y != x and cls[y] == b]
                cs = []
                for y in ys:
                    zeta = (X[y] @ e1 + 1j * (X[y] @ e2)) ** k
                    cs.append(self.phi(a, b, k, np.array([X[x] @ X[y]]))[0][nb["idx"]] * zeta)
                cs = np.array(cs)
                cm = cs - cs.mean(axis=0)
                Vm = mats[nb["name"]]
                tot += float(np.einsum("yi,ij,yj->", cm.real, Vm, cm.real) + np.einsum("yi,ij,yj->", cm.imag, Vm, cm.imag))
        return tot


def selftest(seed=0):
    """Algebraic identity of the extended program at a random configuration and random values of all unknowns:
       sum_pairs H - rooted(F) - variance(V) - objective = sum_triples (SOS - residual) - sum_pairs residual."""
    from fractions import Fraction as F
    rng = np.random.default_rng(seed)
    sizes = [1, 3, 4] if seed % 2 == 0 else [1, 1, 2, 3]
    C, N = len(sizes), sum(sizes)
    X = rng.standard_normal((N, 3)); X /= np.linalg.norm(X, axis=1)[:, None]
    cls = [c for c, n in enumerate(sizes) for _ in range(n)]
    Gm = X @ X.T
    pb = {}
    for a, b in itertools.combinations_with_replacement(range(C), 2):
        vals = [Gm[i, j] for i in range(N) for j in range(N) if i != j and cls[i] == a and cls[j] == b]
        if not vals:
            continue
        lo, hi = max(min(vals) - 0.07, -1.0), min(max(vals) + 0.07, 0.99)
        pb[f"{a},{b}"] = [str(F(lo).limit_denominator(1000)), str(F(hi).limit_denominator(1000))]
    cfg = {"N": N, "D": 6, "class_sizes": sizes, "pair_bounds": pb, "var_blocks": True, "minor_deg": 10, "zonal": 9}
    m = ModelY(cfg)
    vpsd, vfree = rng.standard_normal(m.npsd), rng.standard_normal(m.nfree)
    mats = m.mats(vpsd)
    r = m.BP @ vpsd + m.BF @ vfree - m.rhs
    EH = 0.0
    for i, j in itertools.combinations(range(N), 2):
        e = tuple(sorted((cls[i], cls[j])))
        EH += float(m.uni(f"H_{e[0]}_{e[1]}", e, np.array([Gm[i, j]]), vfree)[0])
    rooted = 0.0
    for x in range(N):
        a = cls[x]
        e1 = np.cross(X[x], [1.0, 0.3, -0.2]); e1 /= np.linalg.norm(e1)
        e2 = np.cross(X[x], e1)
        for k in range(m.d + 1):
            blk = m.Fblk[a][k]
            if blk is None:
                continue
            w = np.zeros(blk["n"], complex)
            if k == 0:
                w[0] += 1.0
            for y in range(N):
                if y != x:
                    zeta = (X[y] @ e1 + 1j * (X[y] @ e2)) ** k
                    w += m.phi(a, cls[y], k, np.array([Gm[x, y]]))[0] * zeta
            Fm = mats[blk["name"]]
            rooted += float(w.real @ Fm @ w.real + w.imag @ Fm @ w.imag)
    var = m.varforms(mats, X, cls)
    ztrace = sum(float(np.trace(mats[nb["name"]])) for nb in m.zblk.values())
    left = EH - rooted - var - (m.bound(vfree, vpsd) + ztrace)        # the two-point terms only shift the objective
    # the minorant identities with the two-point terms:  (1 + xi) s1 + (1 - xi) s2 + s K(1 - s^2/2) - 1 = residual
    errm = 0.0
    zsum = 0.0
    for (a, b) in m.edges:
        eq = m.eq_by[f"M_{a}_{b}"]
        slo, shi = eq["sbox"]
        sv = slo + (shi - slo) * rng.random(5)
        lhs = m.minor((a, b), vfree, mats, sv) + sv * m.zonal_pair(mats, a, b, 1 - sv * sv / 2) - 1.0
        errm = max(errm, float(np.max(np.abs(lhs - m.coef_eval(f"M_{a}_{b}", r, sv)))))
    # the two-point sum itself:  sum_{x,y} C[cl x, cl y] P_n(x.y) = sum_pairs (zonal_pair) + trace
    import tp
    for i, j in itertools.combinations(range(N), 2):
        zsum += float(m.zonal_pair(mats, cls[i], cls[j], np.array([Gm[i, j]]))[0])
    zdirect = 0.0
    for n, nb in m.zblk.items():
        Cn = mats[nb["name"]]
        for i in range(N):
            for j in range(N):
                zdirect += Cn[cls[i], cls[j]] / np.sqrt(sizes[cls[i]] * sizes[cls[j]]) * float(tp.gegen_norm(np.array([min(1.0, Gm[i, j])]), n, 3)[n][0])
    print(f"   two-point terms: minorant identity error {errm:.2e}; sum_pairs + trace - direct double sum = {zsum + ztrace - zdirect:+.2e}")
    right = 0.0
    for tri in itertools.combinations(range(N), 3):
        i, j, k = sorted(tri, key=lambda q: cls[q])
        tr = (cls[i], cls[j], cls[k])
        pts = (np.array([Gm[i, j]]), np.array([Gm[i, k]]), np.array([Gm[j, k]]))
        right += float(m.sos(tr, mats, *pts)[0] - m.coef_eval("T_" + "_".join(map(str, tr)), r, pts)[0])
    for i, j in itertools.combinations(range(N), 2):
        e = tuple(sorted((cls[i], cls[j])))
        right -= float(m.coef_eval(f"L_{e[0]}_{e[1]}", r, np.array([Gm[i, j]]))[0])
    return left, right, len(m.vblk)


def run(cfg, solver="clarabel", threads=1, tol=1e-9, max_iter=200, verbose=False, save=None, params=None):
    N = int(cfg["N"])
    t0 = time.time()
    m = ModelY(cfg)
    t_build = time.time() - t0
    if solver == "clarabel":
        sol = tbx.solve_clarabel(m, threads, tol, max_iter, verbose)
        extra = dict(primal_obj=float(m.rhs @ sol["y"]), r_prim=sol["r_prim"], r_dual=sol["r_dual"], solver="clarabel " + __import__("clarabel").__version__)
        if sol["status"] in ("Solved", "AlmostSolved"):
            sol["status"] = f"Solved@{sol['tol']:.0e}" if sol["status"] == "Solved" else f"Solved@{sol['tol_reduced']:.0e}"
    else:
        sol = tbx.solve_sdpa(m, threads, tol, max_iter, verbose, params, 0.0)
        extra = dict(primal_obj=float(m.rhs @ sol["y"]), solver="sdpa (sdpap), double precision")
    ev, mats, eig = tbx.evaluate(m, sol)
    if m.zblk:
        # the pair polynomial that has to stay below the potential is K_ab = H_ab + two-point terms: redo the minorant
        # loss of tbx.evaluate (which looks at H_ab alone) and the corrected bound; negative eigenvalues of the new blocks
        loss_min, vmaxK = 0.0, -1e9
        for (a, b) in m.edges:
            lo, hi = m.bounds[(a, b)]
            fine = np.linspace(lo, hi, 20001)
            kv = m.uni(f"H_{a}_{b}", (a, b), fine, sol["vfree"]) + m.zonal_pair(mats, a, b, fine)
            v = float(np.max(kv - tb2.coulomb(fine)))
            vmaxK = max(vmaxK, v)
            loss_min += m.pairs(a, b) * max(v, 0.0)
        loss_z = sum(max(-float(eig[nb["name"]][0]), 0.0) * m.N for nb in m.zblk.values())
        ev["loss_minorant_H_alone"] = ev["loss_minorant"]
        ev["loss_minorant"] = loss_min
        ev["loss_zonal_eig"] = loss_z
        ev["violation_max"] = vmaxK
        ev["bound_safe"] = ev["dual_obj"] - ev["loss_identity"] - ev["loss_link"] - ev["loss_eig"] - loss_min - loss_z - ev.get("loss_stat", 0.0)
    ref = float(cfg.get("reference", float("nan")))
    vmin = min([float(eig[nb["name"]][0]) for nb in m.vblk.values()], default=0.0)
    vmax = max([float(eig[nb["name"]][-1]) for nb in m.vblk.values()], default=0.0)
    rec = {"kind": "n16-typed-bound", "name": cfg.get("name"), "N": N, "D": m.D, "class_sizes": m.sizes, "var_blocks": bool(m.vblk),
           "n_var_blocks": len(m.vblk), "var_eig_min": vmin, "var_eig_max": vmax, "zonal": len(m.zblk), "minor_deg": m.Dm,
           "zonal_trace": float(sum(np.trace(mats[nb["name"]]) for nb in m.zblk.values())),
           "pair_extra": bool(cfg.get("pair_extra")), "meta": cfg.get("meta"),
           "status": sol["status"], "iterations": sol["iterations"], "bound": ev["dual_obj"], "reference": ref,
           "minus_ref": ev["dual_obj"] - ref, "safe_minus_ref": ev["bound_safe"] - ref, "primal_minus_ref": extra["primal_obj"] - ref,
           **ev, **extra, "build_s": round(t_build, 2), "solve_s": round(sol["solve_s"], 2), "equations": m.neq,
           "free_variables": m.nfree, "psd_scalar": m.npsd, "psd_blocks": len(m.psd), "threads": threads, "tolerance": tol,
           "maxrss_mb": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
           "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if save:
        np.savez_compressed(save, y=sol["y"], vfree=sol["vfree"], vpsd=sol["vpsd"])
    return rec, m, sol


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("config")
    ap.add_argument("--solver", default="clarabel")
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--max-iter", type=int, default=200)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--save", default=None)
    ap.add_argument("--param", action="append", default=[])
    ap.add_argument("--over", action="append", default=[], help="override a key of the configuration, KEY=JSON")
    a = ap.parse_args()
    if a.config == "selftest":
        for s in range(4):
            l, r, nv = selftest(s)
            print(f"seed {s}: left {l:+.10f} right {r:+.10f} difference {l - r:+.2e}  ({nv} variance blocks)")
        sys.exit(0)
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    params = {k: float(v) for k, v in (p.split("=") for p in a.param)}
    rec, m, sol = run(cfg, a.solver, a.threads, a.tol, a.max_iter, a.verbose, a.save, params)
    json.dump(rec, sys.stdout, indent=1, default=float)
