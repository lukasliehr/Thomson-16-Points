"""Exact local data for N16. The checker uses two PSD witnesses.
The witness construction is adapted from Lean4CAP/scripts/local_data.py.
"""
from fractions import Fraction as Fr
from pathlib import Path
from competitor import ROOT, reference
from certgen import psd
import mpmath as mp
import time
N=16
SP=SC=60
n33=3*N
PAIRS=[(i,j)for j in range(N)for i in range(j)]

class Data:
    def __init__(self, P, A, B, C):
        self.P, self.A, self.B, self.C = P, A, B, C     # P[i][c] integers (scale 2^SP); A, B, C[i][j] (scale 2^SC)

    def T(self, i, j):                                     # <P_i, P_j>, scale 2^(2 SP)
        return sum(self.P[i][c] * self.P[j][c] for c in range(3))


def pt(k):
    return k // 3


def co(k):
    return k % 3


def Lu(D, i, j, k):
    """The linear form L_ij = <p_i, u_j> + <u_i, p_j> at the coordinate k; scale 2^SP."""
    if pt(k) == i:
        return D.P[j][co(k)]
    if pt(k) == j:
        return D.P[i][co(k)]
    return 0


def psi2(D, i, j, k, l):
    """Twice the bilinear table of psi_ij(u) = <u_i, u_j> - t/2 (|u_i|^2 + |u_j|^2); scale 2^(2 SP)."""
    if pt(k) == i and pt(l) == j and co(k) == co(l):
        return 2 << (2 * SP)
    if pt(k) == pt(l) and pt(k) in (i, j) and co(k) == co(l):
        return -D.T(i, j)
    return 0


def pen(D, k, l):
    """The table of the penalty  sum_i <p_i, u_i>^2 + |sum_i p_i x u_i|^2; scale 2^(2 SP)."""
    i, j, c, d = pt(k), pt(l), co(k), co(l)
    v = 0
    if i == j:
        v += D.P[i][c] * D.P[i][d]
    # (p_i x u_i) . (p_j x u_j) = <p_i,p_j><u_i,u_j> - <p_i,u_j><u_i,p_j>
    v += (D.T(i, j) if c == d else 0) - D.P[i][d] * D.P[j][c]
    return v


def qtab(D, kap, K, k, l):
    """`qtab` of the kernel: the table of  2^181 (sum (a psi + b L^2) + Kpen pen - kappa |u|^2);
    `K = Kpen 2^61`, `kap = kappa 2^181`."""
    v = 0
    for (i, j) in PAIRS:
        v += D.A[i][j] * psi2(D, i, j, k, l) + 2 * D.B[i][j] * Lu(D, i, j, k) * Lu(D, i, j, l)
    v += K * pen(D, k, l)
    if k == l:
        v -= kap
    return v


def rtab(D, sig, K, k, l):
    """`rtab` of the kernel: the table of  2^120 (sum L^2 + K pen - sigma2 |u|^2); `sig = sigma2 2^120`."""
    v = 0
    for (i, j) in PAIRS:
        v += Lu(D, i, j, k) * Lu(D, i, j, l)
    v += K * pen(D, k, l)
    if k == l:
        v -= sig
    return v


def upper(q, k, s):
    """`upper` of the kernel: the entry (k, k + s) of the upper triangle of the symmetric matrix of a table."""
    return q(k, k) if s == 0 else q(k, k + s) + q(k + s, k)


def enc_pair(D, E, i, j):
    """`encPair` of the kernel."""
    T = D.T(i, j)
    q = (1 << 121) - 2 * T
    if q <= 0:
        return False
    A, B, C = D.A[i][j], D.B[i][j], D.C[i][j]
    q3, q5, q7 = q ** 3, q ** 5, q ** 7
    return (E < A and (A - E) ** 2 * q3 <= 1 << 480 <= (A + E) ** 2 * q3
            and 3 * E < 2 * B and (2 * B - 3 * E) ** 2 * q5 <= 9 << 720 <= (2 * B + 3 * E) ** 2 * q5
            and 5 * E < 2 * C and (2 * C - 5 * E) ** 2 * q7 <= 25 << 960 <= (2 * C + 5 * E) ** 2 * q7)


def grad(D):
    """The residual: `gI` of the kernel, scale 2^240."""
    out = []
    for i in range(N):
        F = [sum(D.A[i][j] * D.P[j][c] for j in range(N) if j != i) for c in range(3)]
        mu = sum(F[c] * D.P[i][c] for c in range(3))
        out.append([(F[c] << 120) - mu * D.P[i][c] for c in range(3)])
    return out


def isqrt_up(n):
    from math import isqrt
    r = isqrt(n)
    return r if r * r == n else r + 1


def hexn(v):
    assert v >= 0
    return "0" if v == 0 else f'hex% "{v:x}"'


def zlit(v):
    return f"({hexn(v)}, 0)" if v >= 0 else f"(0, {hexn(-v)})"


def nlist(xs):
    return "[" + ", ".join(hexn(x) for x in xs) + "]"


def params_lit(P):
    return f"⟨{P.n}, {P.w}, {P.a}, {P.aL}, {P.p2}, {P.e}, {P.nb}⟩"


def witness(X, name):
    a = max(abs(x) for row in X for x in row).bit_length() + 2
    t0 = time.time()
    P, L = psd.make_witness(X, a)
    rows, cols = psd.pack_rows(P.w, P.a, X), psd.pack_cols(P, L)
    assert psd.check(P, rows, cols), name
    print(f"{name}: witness with p2 = {P.p2}, slot width {P.w}, {time.time() - t0:.1f} s", flush=True)
    return P, rows, cols



def main():
    mp.mp.dps=100
    X=[[mp.mpf(str(v)) for v in x]for x in reference()]
    rec={}
    P = [[int(mp.nint(c * (1 << SP))) for c in x] for x in X]
    A = [[0] * N for _ in range(N)]
    B = [[0] * N for _ in range(N)]
    C = [[0] * N for _ in range(N)]
    D = Data(P, A, B, C)
    for (i, j) in PAIRS:
        w = 1 / mp.sqrt(mp.mpf((1 << (2 * SP + 1)) - 2 * D.T(i, j)) / (1 << (2 * SP)))
        A[i][j] = A[j][i] = int(mp.nint(w ** 3 * (1 << SC)))
        B[i][j] = B[j][i] = int(mp.nint(mp.mpf(3) / 2 * w ** 5 * (1 << SC)))
        C[i][j] = C[j][i] = int(mp.nint(mp.mpf(5) / 2 * w ** 7 * (1 << SC)))
    # ----- the small checks -----------------------------------------------------------------------------------
    E = next(e for e in range(1, 64) if all(enc_pair(D, e, i, j) for i, j in PAIRS))
    g = grad(D)
    Gam = isqrt_up(sum(x * x for row in g for x in row))
    Ra = max(sum(A[i][j] for j in range(N) if j != i) for i in range(N))
    Rb = max(sum(B[i][j] for j in range(N) if j != i) for i in range(N))
    Rc = max(sum(C[i][j] for j in range(N) if j != i) for i in range(N))
    Ra, Rb, Rc = (((r >> 50) + 1) << 50 for r in (Ra, Rb, Rc))           # rounded up to multiples of 2^-10
    enorm = max(abs(D.T(i, i) - (1 << 120)) for i in range(N))
    enorm = 1 << enorm.bit_length()
    tmax = (2<<120)//3
    assert all(D.T(i, j) <= tmax for i, j in PAIRS)
    rec.update(E=E, Gam=str(Gam), gamma=float(Fr(Gam, 1 << 240)), Ra=float(Fr(Ra, 1 << 60)), Rb=float(Fr(Rb, 1 << 60)),
               Rc=float(Fr(Rc, 1 << 60)), norm_bound=float(Fr(enorm, 1 << 120)), tmax="2/3",
               t_largest=float(Fr(max(D.T(i, j) for i, j in PAIRS), 1 << 120)))
    # ----- the matrices of E2 ---------------------------------------------------------------------------------
    KQ, KAP = 1 << 14, Fr(1, 8)
    kap, Kq = int(KAP * (1 << 181)), KQ << 61
    XQ = [[upper(lambda k, l: qtab(D, kap, Kq, k, l), k, s) for s in range(n33 - k)] for k in range(n33)]
    PQ, rowsQ, colsQ = witness(XQ, "hess")
    KR, SIG = 64, Fr(4, 1)
    sig = int(SIG * (1 << 120))
    XR = [[upper(lambda k, l: rtab(D, sig, KR, k, l), k, s) for s in range(n33 - k)] for k in range(n33)]
    PR, rowsR, colsR = witness(XR, "rig")
    head = ("module\n\npublic import N16.Local.Kernel\n{imp}import CAPNumeral.Hex\n\n/-!\n# {title}\n\n"
            "This file is generated by `python scripts/local_data.py`. Do not edit.\n-/\n\n"
            "set_option maxRecDepth 10000000\nset_option maxHeartbeats 0\n\n@[expose] public section\n\nnamespace N16.LData\n\n"
            "open N16.Local\n\n")
    t = head.format(imp="", title="The local constants for sixteen points: the reference configuration, the coefficients and the matrix factors")
    t += "/-- The reference configuration and the coefficients: scale `2^60`. -/\nnoncomputable def dat : Dat :=\n  ⟨["
    t += ",\n    ".join("[" + ", ".join(zlit(c) for c in p) + "]" for p in P) + "],\n   ["
    for M, sep in ((A, "],\n   ["), (B, "],\n   ["), (C, "]⟩\n\n")):
        t += ",\n    ".join(nlist(r) for r in M) + sep
    t += f"noncomputable def encE : Nat := {E}\n\n"
    t += f"noncomputable def gam : Nat := {hexn(Gam)}\n\n"
    t += f"noncomputable def rowA : Nat := {hexn(Ra)}\nnoncomputable def rowB : Nat := {hexn(Rb)}\nnoncomputable def rowC : Nat := {hexn(Rc)}\n\n"
    t += f"noncomputable def normE : Nat := {hexn(enorm)}\n\nnoncomputable def tmax : Nat := {hexn(tmax)}\n\n"
    t += f"/-- `kappa 2^181` with `kappa = {KAP}`. -/\nnoncomputable def kap : Nat := {hexn(kap)}\n\n"
    t += f"/-- The factor of the penalty of the Hessian, `{KQ}`, times `2^61`. -/\nnoncomputable def penQ : Nat := {hexn(Kq)}\n\n"
    t += f"/-- `sigma² 2^120` with `sigma² = {SIG}`. -/\nnoncomputable def sig : Nat := {hexn(sig)}\n\n"
    t += f"noncomputable def penR : Nat := {KR}\n\n"
    for nm, PP, rows, cols in (("Q", PQ, rowsQ, colsQ), ("R", PR, rowsR, colsR)):
        t += f"noncomputable def par{nm} : CAP.PSD.Params := {params_lit(PP)}\n\n"
        t += f"noncomputable def rows{nm} : Nat := {hexn(rows)}\n\nnoncomputable def cols{nm} : Nat := {hexn(cols)}\n\n"
    for nm, stmt in (("enc_ok", "encOk dat encE"), ("sym_ok", "symOk dat"), ("grad_ok", "gradOk dat gam"),
                     ("rows_ok", "rowsOk dat rowA rowB rowC"), ("norm_ok", "normOk dat normE"), ("top_ok", "topOk dat tmax"),
                     ("hess_ok", "hessOk dat kap penQ parQ rowsQ colsQ"), ("rig_ok", "rigOk dat sig penR parR rowsR colsR"),
                     ):
        t += f"theorem {nm} : {stmt} = true := by\n  decide +kernel\n\n"
    t += "end N16.LData\n"
    (ROOT/'Certificates/Local/Data.lean').write_text(t)
    print(rec)

if __name__=='__main__':main()
