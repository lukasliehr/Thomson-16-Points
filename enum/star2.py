"""A point with exactly d points within the closing threshold th2 (the d points labelled, their mutual pairs free):
bound of the typed model, for th2 = 0.4 (the contact threshold of the strategy) and lower closing thresholds."""
import sys, json, os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, ".")
import tby
from fractions import Fraction as F
E = 92.911655302544943
def cfg(d, th2, D, zonal=12):
    n = d + 1
    pb = {}
    t2 = str(F(th2).limit_denominator(100))
    for a in range(1, n):
        pb[f"0,{a}"] = [t2, "19/25"]
        for b in range(a + 1, n):
            pb[f"{a},{b}"] = ["-1", "19/25"]
        pb[f"{a},{n}"] = ["-1", "19/25"]
    pb[f"0,{n}"] = ["-1", t2]
    pb[f"{n},{n}"] = ["-1", "19/25"]
    return dict(N=16, name=f"star{d}-{th2}", D=D, class_sizes=[1] * n + [16 - n], pair_bounds=pb, box_products=False, reference=E, zonal=zonal, minor_deg=max(zonal, D))
D = int(sys.argv[1])
for th2 in [float(x) for x in sys.argv[2].split(",")]:
    out = []
    for d in [int(x) for x in sys.argv[3].split(",")]:
        rec, m, sol = tby.run(cfg(d, th2, D), "clarabel", 1, 1e-8, 200)
        out.append(f"d={d}: {rec['minus_ref']:+.4f} ({rec['solve_s']:.0f}s)")
    print(f"D={D} closing threshold {th2}: " + "  ".join(out), flush=True)
