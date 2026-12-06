"""Untyped three-point bound on the class {all inner products >= lo} for several lo (floating point, sampled; evidence only).

usage: los.py D S N KLIST LOLIST OUT.jsonl [procs=6] [rounds=10] [lpdeg=40]
Prints bound - E* for every (K, lo): positive means that no configuration of the class has energy <= E* (numerically).
"""
import sys, json, time
import numpy as np
import multiprocessing as mp
import tp


def job(a):
    d, s, N, K, lo, rounds, lpdeg = a
    t0 = time.time()
    z = np.load(f"../runs/cand/cand_d{d}_s{s:g}_N{N}.npz")
    Y, Estar = z["Y"], float(z["E"])
    lb, coef = tp.lp_bound(N, d, s)
    cut, _ = tp.lp_slack_cut(N, d, s, coef, Estar)
    tm = min(0.999, cut + 1e-3)
    r = tp.three_point(N, K, d, s, lo, tm, rounds=rounds, threads=1, extra=tp.triples_of(Y), lpdeg=lpdeg)
    return dict(N=N, d=d, s=s, K=K, lo=lo, lpdeg=lpdeg, tmax=tm, Estar=Estar, TP=r["e"], margin=r["e"] - Estar,
                margin_corr=r["e_corr"] - Estar, rounds=len(r["hist"]), status=r["hist"][-1]["status"],
                minslack=r["hist"][-1]["minslack"], secs=time.time() - t0)


if __name__ == "__main__":
    d, s, N = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    Ks = [int(k) for k in sys.argv[4].split(",")]
    los = [float(x) for x in sys.argv[5].split(",")]
    out = sys.argv[6]
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 6
    rounds = int(sys.argv[8]) if len(sys.argv) > 8 else 10
    lpdeg = int(sys.argv[9]) if len(sys.argv) > 9 else 40
    jobs = sorted([(d, s, N, K, lo, rounds, lpdeg) for K in Ks for lo in los], key=lambda a: (a[3], a[4]))
    with mp.Pool(procs) as pool, open(out, "a") as fh:
        for rec in pool.imap_unordered(job, jobs):
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            print(f"N={rec['N']} K={rec['K']:2d} lo={rec['lo']:+.3f} bound-E*={rec['margin']:+.4e} (corrected {rec['margin_corr']:+.4e}) "
                  f"{rec['status']} rounds={rec['rounds']} t={rec['secs']:.0f}s", flush=True)
