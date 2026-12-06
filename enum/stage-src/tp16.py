"""Untyped three-point bound for 16 points (tp.py of the feasibility study) with the solution saved, so that the slack
function lam_0(u, v, t) can be evaluated afterwards (lam16.py).  Sampled constraints with cutting planes: the value is
an upper estimate of the true relaxation value; floating point, evidence only.

usage: tp16.py K TMAX OUT.npz [rounds=10] [threads=2] [lpdeg=40]
"""
import sys, json, time
import numpy as np
import tp

K, tmax, out = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 10
threads = int(sys.argv[5]) if len(sys.argv) > 5 else 2
lpdeg = int(sys.argv[6]) if len(sys.argv) > 6 else 40
N = 16
z = np.load("../runs/cand_d3_s1_N16.npz")
Y, Estar = z["Y"], float(z["E"])
extra = [tp.triples_of(Y), tp.triples_of(z["Y2"])]
import os
try:
    S = np.load(os.path.expanduser("~/N16/runs/stationary_low.npy")).reshape(-1, 16, 3)
    for Z in S[:12]:
        Z = Z / np.linalg.norm(Z, axis=1, keepdims=True)
        extra.append(tp.triples_of(Z))
except Exception as e:
    print("no stationary file:", e)
extra = np.vstack(extra)
t0 = time.time()
r = tp.three_point(N, K, 3, 1.0, -1.0, tmax, rounds=rounds, threads=threads, extra=extra, lpdeg=lpdeg,
                   log=lambda rec: print("  ", json.dumps(rec), flush=True))
print(f"RESULT N={N} K={K} tmax={tmax} lpdeg={lpdeg} E*={Estar:.12f} TP={r['e']:.10f} gap={Estar - r['e']:.6e} gap_corr={Estar - r['e_corr']:.6e} "
      f"secs={time.time() - t0:.0f}", flush=True)
np.savez(out, x=r["x"], K=K, tmax=tmax, lpdeg=lpdeg, e=r["e"], e_corr=r["e_corr"], Estar=Estar)
