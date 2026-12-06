"""Which kernel blocks matter?  The untyped bound (one class of 16 points) of degree K with the blocks cut:
    python blocks.py K JMAX NMAX        (JMAX: highest order j of a block; NMAX: largest order of a block matrix)"""
import sys, time
import tq, tqb
K, jmax, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
m = tq.TQ([16], {(0, 0): (-1.0, 0.76)}, K=K, L=24, dh=0, jmax=jmax, nmax=nmax)
t0 = time.time()
r = tqb.run(m, rounds=12, ng=K + 8, ngw=0.0, nrand=100000, maxadd=2000, stop_above=None, stop_below=None, margin=None)
vals = [round(h["val"], 5) for h in r["hist"]]
print(f"K={K} jmax={jmax} nmax={nmax}: {m.nvar} unknowns, value - E* by round {vals}, safe {r['safe']:+.5f}, {r['status']}, {time.time() - t0:.0f} s", flush=True)
