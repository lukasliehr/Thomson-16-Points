"""Candidate and landscape for 16 points on S^2: verification of the numbers the strategy builds on.
Floating point; evidence only.

usage: basics16.py [OUT.json]
Reads ../runs/cand_d3_s1_N16.npz (X*, second minimum) and, read only, the stationary configurations saved by the earlier
attack in ~/N16/runs (stationary_010.npy, saddle_S.npy, other_minima.npy, stationary_low.npy).
"""
import sys, json, os
import numpy as np
import geo16 as g

np.set_printoptions(linewidth=200, precision=6, suppress=True)
out = sys.argv[1] if len(sys.argv) > 1 else "../runs/basics16.json"
X, Y2 = g.load_candidate()
res = {}

# ---- the candidate
X = g.relax(X)
E = g.energy(X)
G = X @ X.T
v = np.sort(G[g.IU])
print(f"E* = {E:.15f}   gradient {np.abs(g.grad_tangent(X)).max():.2e}")
vals, mult = np.unique(np.round(v, 9), return_counts=True)
print("inner products (value, multiplicity):")
for a, m in zip(vals, mult):
    print(f"   {a:+.9f}  x{m}   angle {np.degrees(np.arccos(a)):7.3f}")
gaps = sorted(((v[i + 1] - v[i], v[i], v[i + 1], i + 1) for i in range(len(v) - 1)), reverse=True)[:4]
print("largest gaps of the sorted inner products (gap, below, above, number of pairs below):", [(round(a, 4), round(b, 4), round(c, 4), 120 - d) for a, b, c, d in gaps])
ev = g.hess_eigs(X)
print("Hessian eigenvalues (32):", np.round(ev, 5))
U = g.potentials(X)
print("potentials U_i:", np.round(U, 6), " sum/2 =", U.sum() / 2)
res["Estar"] = E
res["ips"] = [(float(a), int(m)) for a, m in zip(vals, mult)]
res["hess"] = ev.tolist()
res["U"] = U.tolist()

# ---- contact graph
for theta in (0.30, 0.35, 0.40):
    A = g.contact(X, theta)
    deg = A.sum(1)
    aut = g.automorphisms(A)
    print(f"theta={theta}: edges {A.sum() // 2}, degrees {sorted(deg.tolist())}, |Aut(graph)| = {len(aut)}")
A = g.contact(X, 0.35)
deg = A.sum(1)
hubs = np.nonzero(deg == 6)[0]
print("hubs (degree 6):", hubs, " hub-hub inner products:", np.round(G[np.ix_(hubs, hubs)][np.triu_indices(4, 1)], 6))
# symmetries of X* as permutations
aut = g.automorphisms(A)
sym = [p for p in aut if np.abs(G[np.ix_(p, p)] - G).max() < 1e-8]
print(f"graph automorphisms {len(aut)}, of which symmetries of the Gram matrix {len(sym)}")
nonsym = [p for p in aut if np.abs(G[np.ix_(p, p)] - G).max() >= 1e-8]
if nonsym:
    d = [np.abs(G[np.ix_(p, p)] - G).max() for p in nonsym]
    print("   other graph automorphisms: sup-distance of the relabelled Gram matrix to G*:", np.round(sorted(set(np.round(d, 6))), 6))
res["aut_graph"] = len(aut)
res["sym"] = len(sym)

# ---- hole potential
hv, hy, hall = g.hole_potential(X)
print(f"min_y V(y) = {hv:.6f}; local minima of V: {hall}")
res["hole"] = hv

# ---- other stationary points saved by the earlier attack (read only)
base = os.path.expanduser("~/N16/runs/")
for name in ("stationary_010.npy", "saddle_S.npy", "other_minima.npy", "stationary_low.npy"):
    try:
        S = np.load(base + name)
    except Exception as e:
        print(name, "not readable:", e)
        continue
    S = S.reshape(-1, 16, 3)
    print(f"{name}: {len(S)} configurations")
    rows = []
    for k, Z in enumerate(S):
        Z = g.normalize(Z)
        Ez = g.energy(Z)
        gr = np.abs(g.grad_tangent(Z)).max()
        evz = g.hess_eigs(Z)
        idx = int((evz < -1e-7).sum())
        Az = g.contact(Z, 0.35)
        dz = sorted(Az.sum(1).tolist())
        Gz = Z @ Z.T
        vz = np.sort(Gz[g.IU])
        dm, perm = g.kabsch_match(X, Z)
        rows.append(dict(k=k, dE=Ez - E, grad=gr, index=idx, edges=int(Az.sum() // 2), degs=dz, tmax=float(vz[-1]), tmin=float(vz[0]), dstar=dm,
                         ev=evz[:6].tolist()))
        if len(S) <= 12 or k < 12:
            print(f"   {k:3d}: E-E* = {Ez - E:+.6f} grad {gr:.1e} index {idx} lowest ev {np.round(evz[:5], 4)} edges(0.35) {Az.sum() // 2} "
                  f"degrees {''.join(map(str, dz))} tmax {vz[-1]:.4f} tmin {vz[0]:.4f} d*(X*) {dm:.4f}")
    res[name] = rows

# ---- the second minimum of the candidate file
Y2 = g.relax(Y2)
E2 = g.energy(Y2)
ev2 = g.hess_eigs(Y2)
A2 = g.contact(Y2, 0.35)
G2 = Y2 @ Y2.T
v2 = np.sort(G2[g.IU])
dm, perm = g.kabsch_match(X, Y2)
print(f"second minimum: E - E* = {E2 - E:.9f}, lowest ev {np.round(ev2[:6], 5)}, edges {A2.sum() // 2}, degrees {sorted(A2.sum(1).tolist())}, "
      f"|Aut| {len(g.automorphisms(A2))}, tmax {v2[-1]:.4f}, tmin {v2[0]:.4f}, d*(X*) = {dm:.4f}")
gaps2 = sorted(((v2[i + 1] - v2[i], v2[i], v2[i + 1], 120 - i - 1) for i in range(len(v2) - 1)), reverse=True)[:3]
print("   largest gaps:", [(round(a, 4), round(b, 4), round(c, 4), d) for a, b, c, d in gaps2])
sym2 = [p for p in g.automorphisms(A2) if np.abs(G2[np.ix_(p, p)] - G2).max() < 1e-7]
print("   symmetries of its Gram matrix:", len(sym2), " isomorphic to the graph of X*:", g.iso_map(A, A2) is not None)
print("   potentials:", np.round(np.sort(g.potentials(Y2)), 5), " hole:", round(g.hole_potential(Y2)[0], 5))
res["second"] = dict(dE=E2 - E, ev=ev2[:8].tolist(), edges=int(A2.sum() // 2), dstar=dm)
json.dump(res, open(out, "w"), indent=1)
