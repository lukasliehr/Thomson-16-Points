"""Piece 3: numerical checks around Lemma 13 (standard library only; floating point, evidence only).

  * the candidate X* of runs/cand_d3_s1_N16.npz (key Y): P^T P against 16/3, and its Gram matrix against the centre tau of
    the near cell (pair_extra) and against the box N+;
  * kappa;
  * the inequality of the lemma on random configurations: min_Q sum |Q y_i - x*_i|^2 = 32 - 2 (sum of the singular values
    of P^T Y)  against  kappa^2 sum_{i<j} (t_ij - t*_ij)^2;
  * the general inequality (a) on random matrices U, V with V^T U symmetric PSD (other sizes than 16 x 3);
  * the first-order constant (largest dist / |G - G*|_2 for infinitesimal perturbations orthogonal to rotations);
  * the numbers of the paragraph "What it gives with the certificates that exist".
"""
import ast
import json
import math
import os
import random
import struct
import sys
import zipfile
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import ROOT, NEAR, PAIRS, load_frac

N = 16


def npy(z, name):
    b = z.read(name)
    assert b[:6] == b"\x93NUMPY"
    if b[6] == 1:
        hl = struct.unpack("<H", b[8:10])[0]; off = 10
    else:
        hl = struct.unpack("<I", b[8:12])[0]; off = 12
    hdr = ast.literal_eval(b[off:off + hl].decode("latin1"))
    assert hdr["descr"] == "<f8" and not hdr["fortran_order"]
    n = 1
    for s in hdr["shape"]:
        n *= s
    return list(struct.unpack("<%dd" % n, b[off + hl:off + hl + 8 * n])), hdr["shape"]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def jacobi_eigs(S, sweeps=100):
    """Eigenvalues of a symmetric matrix (cyclic Jacobi)."""
    n = len(S)
    A = [list(r) for r in S]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(i + 1, n))
        if off < 1e-30:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted(A[i][i] for i in range(n))


def nuclear(M):
    """Sum of the singular values of a small matrix."""
    return sum(math.sqrt(max(e, 0.0)) for e in jacobi_eigs(matmul(transpose(M), M)))


def normalize(Y):
    out = []
    for r in Y:
        n = math.sqrt(sum(v * v for v in r))
        out.append([v / n for v in r])
    return out


def gram(X):
    return [[sum(a * b for a, b in zip(X[i], X[j])) for j in range(len(X))] for i in range(len(X))]


def main():
    z = zipfile.ZipFile(os.path.join(ROOT, "runs", "cand_d3_s1_N16.npz"))
    flat, shape = npy(z, "Y.npy")
    assert shape == (16, 3)
    P = normalize([flat[3 * i:3 * i + 3] for i in range(N)])
    E = sum((2 - 2 * sum(a * b for a, b in zip(P[i], P[j]))) ** -0.5 for i in range(N) for j in range(i + 1, N))
    print(f"X* from runs/cand_d3_s1_N16.npz: energy {E:.12f} (E* = 92.911655302545)")
    PtP = matmul(transpose(P), P)
    dev = max(abs(PtP[i][j] - (16 / 3 if i == j else 0.0)) for i in range(3) for j in range(3))
    print(f"P^T P - (16/3) I: largest entry {dev:.2e}   (the file is the candidate before the final relaxation of geo16.relax)")
    G = gram(P)
    # the centre tau of the near cell (pair_extra = [-c tau^2, 2 c tau, -c]) and the box N+
    cfg = json.load(open(NEAR))
    c = 0.003
    lo, hi = load_frac(NEAR)
    dmax, inside, slack = 0.0, True, 1.0
    tau = {}
    for i, (a, b) in enumerate(PAIRS):
        e = cfg["pair_extra"][f"{a},{b}"]
        assert abs(e[2] + c) < 1e-15
        tau[(a, b)] = e[1] / (2 * c)
        dmax = max(dmax, abs(tau[(a, b)] - G[a][b]))
        inside &= float(lo[i]) <= tau[(a, b)] <= float(hi[i])
        slack = min(slack, tau[(a, b)] - float(lo[i]), float(hi[i]) - tau[(a, b)])
    print(f"centre tau of the near cell against the Gram matrix of this X* (same labels): largest difference {dmax:.2e}")
    print(f"tau lies in the box N+ of the near cell: {inside} (smallest distance to a face {slack:.4f})")
    vals = sorted(tau.values())
    print(f"values of tau: largest below 0.3: {max(v for v in vals if v < 0.3):.4f}; smallest above 0.3: {min(v for v in vals if v > 0.3):.4f}; largest {vals[-1]:.4f}")

    k2 = 3 / (16 * (math.sqrt(2) - 1))
    print(f"kappa^2 = 3/(16(sqrt2-1)) = {k2:.9f}, kappa = {math.sqrt(k2):.7f}   (text: 0.67281)")

    # the lemma on random configurations (P = this X*, lambda = smallest eigenvalue of P^T P)
    lam = jacobi_eigs(PtP)[0]
    rng = random.Random(11)
    worst, worst_small, viol, ntest = 0.0, 0.0, 0, 0
    for trial in range(60000):
        kind = trial % 4
        if kind == 0:
            sc = 10 ** rng.uniform(-6, 0.3)
            Y = normalize([[v + sc * rng.gauss(0, 1) for v in r] for r in P])
        elif kind == 1:
            Y = normalize([[rng.gauss(0, 1) for _ in range(3)] for _ in range(N)])
        elif kind == 2:                                     # a few points moved
            Y = [list(r) for r in P]
            for _ in range(rng.randint(1, 3)):
                i = rng.randrange(N)
                sc = 10 ** rng.uniform(-4, 0.5)
                Y[i] = [v + sc * rng.gauss(0, 1) for v in Y[i]]
            Y = normalize(Y)
        else:                                               # a reflected or relabelled copy plus noise
            sc = 10 ** rng.uniform(-5, -1)
            perm = list(range(N))
            if rng.random() < 0.5:
                rng.shuffle(perm)
            sg = rng.choice((1, -1))
            Y = normalize([[sg * P[perm[i]][0] + sc * rng.gauss(0, 1), P[perm[i]][1] + sc * rng.gauss(0, 1), P[perm[i]][2] + sc * rng.gauss(0, 1)] for i in range(N)])
        M = matmul(transpose(P), Y)
        lhs = 2 * N - 2 * nuclear(M)                        # min over orthogonal Q of |YQ - P|_F^2
        GY = gram(Y)
        S = sum((GY[i][j] - G[i][j]) ** 2 for i in range(N) for j in range(i + 1, N))
        if S < 1e-22:
            continue
        rhs = (2 * S) / (2 * (math.sqrt(2) - 1) * lam)
        ntest += 1
        ratio = lhs / rhs
        if ratio > 1 + 1e-9:
            viol += 1
        worst = max(worst, ratio)
        if S < 1e-6:
            worst_small = max(worst_small, math.sqrt(max(lhs, 0) / S))
    print(f"lemma on {ntest} random configurations: violations {viol}; largest (left side)/(right side) = {worst:.4f} "
          f"(square root {math.sqrt(worst):.4f}); for small perturbations the largest dist/|G-G*|_2 seen: {worst_small:.4f}")

    # the general inequality (a) on random U, V of other sizes
    viol_a, worst_a = 0, 0.0
    for trial in range(3000):
        n, r = rng.randint(2, 7), rng.randint(1, 3)
        V = [[rng.gauss(0, 1) for _ in range(r)] for _ in range(n)]
        U0 = [[rng.gauss(0, 1) * rng.choice((0.01, 1, 3)) + (V[i][j] if rng.random() < 0.5 else 0) for j in range(r)] for i in range(n)]
        # align U0 so that V^T U is symmetric PSD: polar factor by Newton iteration on M = V^T U0 (r x r)
        M = matmul(transpose(V), U0)
        if r == 1:
            Qm = [[1.0 if M[0][0] >= 0 else -1.0]]
        else:
            X = [list(row) for row in M]
            okp = True
            for _ in range(200):                            # X <- (X + X^-T)/2
                inv = invert(X)
                if inv is None:
                    okp = False
                    break
                Xn = [[0.5 * (X[i][j] + inv[j][i]) for j in range(r)] for i in range(r)]
                d = max(abs(Xn[i][j] - X[i][j]) for i in range(r) for j in range(r))
                X = Xn
                if d < 1e-15:
                    break
            if not okp:
                continue
            Qm = transpose(X)                               # M = Q0^T... : choose R with (M R) symmetric PSD: R = polar(M)^T
        U = matmul(U0, Qm)
        VtU = matmul(transpose(V), U)
        sym = max(abs(VtU[i][j] - VtU[j][i]) for i in range(r) for j in range(r))
        ev = jacobi_eigs([[0.5 * (VtU[i][j] + VtU[j][i]) for j in range(r)] for i in range(r)])
        if sym > 1e-8 or ev[0] < -1e-8:
            continue
        lamV = jacobi_eigs(matmul(transpose(V), V))[0]
        D1 = matmul(U, transpose(U)); D2 = matmul(V, transpose(V))
        left = sum((D1[i][j] - D2[i][j]) ** 2 for i in range(n) for j in range(n))
        right = 2 * (math.sqrt(2) - 1) * lamV * sum((U[i][j] - V[i][j]) ** 2 for i in range(n) for j in range(r))
        if right > 1e-18:
            worst_a = max(worst_a, right / left if left > 0 else float("inf"))
            if left < right * (1 - 1e-9):
                viol_a += 1
    print(f"inequality (a) on random U, V (n x r, r <= 3) with V^T U symmetric PSD: violations {viol_a}; largest right/left = {worst_a:.4f}")

    # first-order constant: tangent perturbations d_i (orthogonal to x_i), dG_ij = x_i.d_j + x_j.d_i
    frames = []
    for x in P:
        a = [1.0, 0.0, 0.0] if abs(x[0]) < 0.9 else [0.0, 1.0, 0.0]
        d = sum(u * v for u, v in zip(a, x))
        e1 = [u - d * v for u, v in zip(a, x)]
        n1 = math.sqrt(sum(v * v for v in e1)); e1 = [v / n1 for v in e1]
        e2 = [x[1] * e1[2] - x[2] * e1[1], x[2] * e1[0] - x[0] * e1[2], x[0] * e1[1] - x[1] * e1[0]]
        frames.append((e1, e2))
    J = []                                                  # 120 x 32
    for (i, j) in PAIRS:
        row = [0.0] * 32
        for k in range(2):
            row[2 * j + k] = sum(u * v for u, v in zip(P[i], frames[j][k]))
            row[2 * i + k] = sum(u * v for u, v in zip(P[j], frames[i][k]))
        J.append(row)
    JtJ = [[sum(J[m][a] * J[m][b] for m in range(120)) for b in range(32)] for a in range(32)]
    ev = jacobi_eigs(JtJ)
    print(f"linearisation: eigenvalues of J^T J: three smallest {ev[0]:.2e}, {ev[1]:.2e}, {ev[2]:.2e} (rotations); next {ev[3]:.6f}; "
          f"first-order constant 1/sqrt = {1 / math.sqrt(ev[3]):.4f}   (text: 0.433 / 0.4327)")

    # the numbers of "What it gives with the certificates that exist"
    gap = Fraction(4552189, 10 ** 16)                       # E~ - B <= 4.552189e-10 (check16.py, run by the reviewer)
    S = gap / Fraction(3, 1000)
    kappa = math.sqrt(k2)
    print(f"sum (t - tau)^2 <= {float(S):.5e}; |G - tau|_2 <= {math.sqrt(S):.5e}; times kappa: {kappa * math.sqrt(S):.5e}; "
          f"1/250 over it: {0.004 / (kappa * math.sqrt(S)):.2f}; 4 x: {4 * kappa * math.sqrt(S):.4e}")
    extra = kappa * math.sqrt(120) * 1e-6
    print(f"tau off by 1e-6 in every entry: plus {extra:.2e}; factor {0.004 / (kappa * math.sqrt(S) + extra):.2f}")


def invert(A):
    n = len(A)
    M = [list(A[i]) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[p][c]) < 1e-14:
            return None
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        M[c] = [v / d for v in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]
                M[r] = [u - f * v for u, v in zip(M[r], M[c])]
    return [row[n:] for row in M]


if __name__ == "__main__":
    main()
