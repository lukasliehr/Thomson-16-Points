"""Local data at X* for the end game (floating point; evidence only).

* Jacobian J of the 120 inner products in the 29 coordinates modulo rotations, its smallest singular value (rigidity),
  the Hessian H of the energy, the smallest generalized eigenvalue c_2 of (H, J^T J): the penalized energy
  E - c sum (t - t*)^2 has a local minimum at X* iff c < c_2.
* Distances in Gram space between X*, its mirror copy in the same contact cell, the T_d saddle and the second minimum.
* Cubic and quartic Taylor coefficients along random directions (size of a Taylor radius).
* Least energy on the faces of boxes B(G*, delta) and in boxes around the saddle (constrained minimisation, upper estimates
  of the true minima): what the slabs of a cover have to beat.

usage: local16.py [OUT.json]
"""
import sys, json, os
import numpy as np
import geo16 as g

np.set_printoptions(linewidth=200, precision=5, suppress=True)
out = sys.argv[1] if len(sys.argv) > 1 else "../runs/local16.json"
X, X2 = g.load_candidate()
X = g.relax(X)
X2 = g.relax(X2)
S = g.normalize(np.load(os.path.expanduser("~/N16/runs/saddle_S.npy")).reshape(16, 3))
E0 = g.energy(X)
G0 = X @ X.T
N = 16
IU = g.IU
res = {}

# ---- tangent coordinates, Jacobian of the inner products, rotations
H, Fr = g.hessian(X)                       # 32 x 32 in tangent frames
J = np.zeros((120, 32))
for p, (i, j) in enumerate(zip(*IU)):
    J[p, 2 * i:2 * i + 2] = Fr[i] @ X[j]
    J[p, 2 * j:2 * j + 2] = Fr[j] @ X[i]
# rotations: tau_i = omega x x_i
R = np.zeros((3, 32))
for a in range(3):
    om = np.eye(3)[a]
    for i in range(N):
        R[a, 2 * i:2 * i + 2] = Fr[i] @ np.cross(om, X[i])
Q, _ = np.linalg.qr(R.T, mode="complete")
B = Q[:, 3:]                                # 32 x 29, orthonormal, orthogonal to the rotations
Hr = B.T @ H @ B
Jr = J @ B
sv = np.linalg.svd(Jr, compute_uv=False)
ev = np.linalg.eigvalsh(Hr)
M = Jr.T @ Jr
import scipy.linalg as sla
gev = sla.eigh(Hr, M, eigvals_only=True)
print(f"Hessian modulo rotations: smallest eigenvalues {ev[:5]}")
print(f"Jacobian of the inner products: singular values {sv[-3:][::-1]} ... {sv[:2]};  |tau|_2 <= {1 / sv[-1]:.4f} |G - G*|_2 to first order")
print(f"generalized eigenvalues of (H, J^T J): smallest {gev[:4]}  ->  c_2 = {gev[0]:.5f}")
res.update(hess=ev.tolist(), sv=sv.tolist(), c2=float(gev[0]))

# ---- copies and other stationary points in Gram space
A = g.contact(X, 0.40)
aut = g.automorphisms(A)
nonsym = [p for p in aut if np.abs(G0[np.ix_(p, p)] - G0).max() > 1e-8]
p = nonsym[0]
Gm = G0[np.ix_(p, p)]
d2m = float(np.sum((Gm - G0)[IU] ** 2))
print(f"mirror copy in the same cell: sup-distance {np.abs(Gm - G0).max():.5f}, |G' - G*|_2^2 over the 120 pairs = {d2m:.5f}; "
      f"pairs with a difference above 0.05: {int(np.sum(np.abs((Gm - G0)[IU]) > 0.05))}")
dS, permS = g.kabsch_match(X, S)
GS = (S[permS]) @ (S[permS]).T
d2S = float(np.sum((GS - G0)[IU] ** 2))
ES = g.energy(S)
print(f"T_d saddle in the labels of X*: sup-distance {dS:.5f}, |G_S - G*|_2^2 = {d2S:.5f}, E - E* = {ES - E0:.6f}; "
      f"penalized energy at the saddle is above E* iff c < {(ES - E0) / d2S:.5f}")
print(f"   distance of the saddle to the mirror copy: {np.abs(GS - Gm).max():.5f}; midpoint check |G_S - (G* + G')/2|_sup = {np.abs(GS - (G0 + Gm) / 2).max():.5f}")
d2, perm2 = g.kabsch_match(X, X2)
G2 = X2[perm2] @ X2[perm2].T
print(f"second minimum: sup-distance {d2:.4f}, |.|_2^2 = {float(np.sum((G2 - G0)[IU] ** 2)):.4f}")
res.update(mirror_sup=float(np.abs(Gm - G0).max()), mirror_l2sq=d2m, saddle_sup=dS, saddle_l2sq=d2S, saddle_dE=ES - E0, c_saddle=(ES - E0) / d2S)

# ---- Taylor coefficients along directions (finite differences of the energy on geodesics modulo rotations)
rng = np.random.default_rng(0)


def move(tau):
    Y = X + np.einsum("ia,iak->ik", tau.reshape(N, 2), Fr)
    return g.normalize(Y)


def taylor(v, h=2e-3):
    es = np.array([g.energy(move(s * h * v)) for s in range(-4, 5)])
    # central differences for derivatives 2, 3, 4
    d2 = (-es[2] + 16 * es[3] - 30 * es[4] + 16 * es[5] - es[6]) / (12 * h * h)
    d3 = (es[6] - 2 * es[5] + 2 * es[3] - es[2]) / (2 * h ** 3)
    d4 = (es[6] - 4 * es[5] + 6 * es[4] - 4 * es[3] + es[2]) / h ** 4
    return d2, d3, d4


w, V = np.linalg.eigh(Hr)
c3max = c4max = 0.0
for q in range(400):
    v = B @ (V[:, q] if q < 29 else rng.normal(size=29))
    v /= np.linalg.norm(v)
    d2_, d3_, d4_ = taylor(v)
    c3max = max(c3max, abs(d3_) / 6)
    c4max = max(c4max, abs(d4_) / 24)
lam = ev[0]
rT = (-c3max + np.sqrt(c3max ** 2 + 2 * lam * c4max)) / (2 * c4max)
print(f"Taylor along 400 directions (normalize(X* + tau)): cubic |T3|/6 <= {c3max:.3f}, quartic |T4|/24 <= {c4max:.2f} (sampled, not maximized);"
      f" lambda/2 - c3 r - c4 r^2 > 0 up to r = {rT:.4f}")
res.update(c3=c3max, c4=c4max, taylor_radius=rT)

# ---- least energy on faces of boxes around X* (other pairs within 2 delta: the shell), per pair orbit and side
sym = [p for p in aut if np.abs(G0[np.ix_(p, p)] - G0).max() < 1e-8]
pairs = list(zip(*IU))
orb = {}
for (i, j) in pairs:
    key = min(tuple(sorted((p[i], p[j]))) for p in sym)
    orb.setdefault(key, []).append((i, j))
print(f"pair orbits under the 12 symmetries: {len(orb)} (sizes {sorted(len(v) for v in orb.values())})")
faces = {}
for delta in (0.04, 0.06, 0.08):
    rows = []
    for key in sorted(orb, key=lambda k: -G0[k]):
        i, j = key
        for side in (+1, -1):
            lo = G0 - 2 * delta
            hi = np.minimum(G0 + 2 * delta, 0.76)
            if side > 0:
                lo[i, j] = lo[j, i] = min(G0[i, j] + delta, 0.76)
            else:
                hi[i, j] = hi[j, i] = G0[i, j] - delta
            starts = [X] + [move(B @ (0.05 * rng.normal(size=29))) for _ in range(3)]
            Em, Xm = g.cell_min(lo, hi, starts)
            rows.append((float(G0[i, j]), side, Em - E0))
    faces[delta] = rows
    vals = [r[2] for r in rows if np.isfinite(r[2])]
    print(f"delta = {delta}: least energy - E* on the 24 slabs 'pair orbit at t* +- delta or beyond, all pairs within 2 delta': min {min(vals):.6f}, median {np.median(vals):.6f}, max {max(vals):.5f}")
    print("     " + "  ".join(f"{t:+.3f}{'+' if s > 0 else '-'}:{e:.5f}" for t, s, e in rows))
res["faces"] = {str(k): v for k, v in faces.items()}

# ---- least energy in boxes around the saddle
Ss = S[permS]
for delta in (0.03, 0.05, 0.08):
    lo, hi = GS - delta, np.minimum(GS + delta, 0.76)
    starts = [Ss, X] + [g.normalize(Ss + 0.02 * rng.normal(size=Ss.shape)) for _ in range(4)]
    Em, Xm = g.cell_min(lo, hi, starts)
    print(f"box around the saddle, half-width {delta}: least energy - E* = {Em - E0:.6f}")
    res[f"saddle_box_{delta}"] = Em - E0
json.dump(res, open(out, "w"), indent=1)
