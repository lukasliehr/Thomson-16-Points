"""How small is the excluded pattern inside an excluded extension?  (floating point; evidence only)

An extension of a pattern is excluded by a certificate on its cell.  The enumeration needs one certificate only for the
*minimal* excluded patterns: every larger pattern that contains one of them is covered by a witness (an induced subgraph).
For a configuration file of ext16.py whose bound is above E*, this program removes labelled points greedily (first those
that are neither the new point nor in contact with it, last labelled first) as long as the corrected bound of the smaller
cell stays above E* + MARGIN, and prints the size of the pattern that remains.

usage: minpat16.py CFG.json [MARGIN=1e-3] [D]      (D: degree of the three-point part, default that of the file)
"""
import sys, json, time
import numpy as np
import tbx
import tby


def bound(cfg):
    m = tby.ModelY(cfg)
    sol = tbx.solve_clarabel(m, 1, 1e-8, 150, False)
    ev, mats, eig = tbx.evaluate(m, sol)
    # corrected bound with the pair polynomial K = H + two-point terms (as in tby.run)
    loss_min = 0.0
    for (a, b) in m.edges:
        lo, hi = m.bounds[(a, b)]
        fine = np.linspace(lo, hi, 4001)
        kv = m.uni(f"H_{a}_{b}", (a, b), fine, sol["vfree"]) + m.zonal_pair(mats, a, b, fine)
        loss_min += m.pairs(a, b) * max(float(np.max(kv - tbx.coulomb(fine))), 0.0)
    loss_z = sum(max(-float(eig[nb["name"]][0]), 0.0) * m.N for nb in m.zblk.values())
    return ev["dual_obj"] - ev["loss_identity"] - ev["loss_link"] - ev["loss_eig"] - loss_min - loss_z, sol["status"]


def sub(cfg, keep):
    """The cell of the labelled points `keep` (indices of the labelled classes of cfg) with the rest as one class."""
    k = len(cfg["class_sizes"]) - 1           # configurations of ext16.py: k labelled points and one class of free points
    N = cfg["N"]
    keep = list(keep)
    kk = len(keep)
    free_iv = ["-1", cfg["pair_bounds"][f"0,{k}"][1]]
    pb = {}
    for a in range(kk):
        for b in range(a + 1, kk):
            i, j = sorted((keep[a], keep[b]))
            pb[f"{a},{b}"] = cfg["pair_bounds"][f"{i},{j}"]
        pb[f"{a},{kk}"] = free_iv
    if N - kk >= 2:
        pb[f"{kk},{kk}"] = free_iv
    out = dict(cfg)
    out.update(class_sizes=[1] * kk + [N - kk], pair_bounds=pb, name=cfg["name"] + f"-sub{kk}")
    return out


if __name__ == "__main__":
    cfg = json.load(open(sys.argv[1]))
    margin = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-3
    if len(sys.argv) > 3:
        cfg["D"] = int(sys.argv[3])
        cfg["minor_deg"] = max(cfg.get("zonal", 0), cfg["D"])
        cfg["name"] += f"-D{cfg['D']}"
    ref = cfg["reference"]
    sizes = cfg["class_sizes"]
    k = len(sizes) - 1                        # labelled points 0..k-1, the new point is k-1
    new = k - 1
    S = set(range(k - 1)) & {a for a in range(k - 1) if cfg["pair_bounds"][f"{a},{new}"][0] != "-1"}
    keep = list(range(k))
    b0, st = bound(sub(cfg, keep))
    print(f"{cfg['name']}: {k} labelled points, new point in contact with {sorted(S)}; corrected bound - E* = {b0 - ref:+.4f} ({st})", flush=True)
    if b0 - ref <= margin:
        print("   not excluded: nothing to do")
        sys.exit(0)
    order = [a for a in reversed(range(k - 1)) if a not in S] + [a for a in reversed(range(k - 1)) if a in S]
    for a in order:
        trial = [x for x in keep if x != a]
        if len(trial) < 3:
            break
        t0 = time.time()
        b, st = bound(sub(cfg, trial))
        ok = b - ref > margin
        print(f"   without point {a}{' (in S)' if a in S else ''}: {len(trial)} labelled, corrected bound - E* = {b - ref:+.4f} ({st}, {time.time() - t0:.0f}s)  {'removed' if ok else 'kept'}", flush=True)
        if ok:
            keep = trial
    print(f"RESULT {cfg['name']}: excluded pattern on {len(keep)} of {k} labelled points: {keep} (new point {new}, S {sorted(S)})", flush=True)
