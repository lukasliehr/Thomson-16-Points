"""Compare the two paths of symcert2.reduce_model on one cell: same kept free columns, same reduced matrices."""
import json, os, resource, sys, time
sys.path.insert(0, os.path.expanduser("~/Extrapolation/N16/top30/try"))
import numpy as np
import symcert2 as sc
cfg = json.load(open(sys.argv[1]))
m = sc.tby.ModelY(cfg)
log = lambda *x: print(*x, flush=True)
out = {}
for mode in ("0", "1"):
    os.environ["SYMCERT2_DENSE"] = mode
    t = time.time()
    red = sc.reduce_model(m, cfg, log)
    out[mode] = red
    print("dense" if mode == "1" else "sparse", "path: %.1f s, max rss so far %.0f MB" % (time.time() - t, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))
a, b = out["0"], out["1"]
print("same kept free columns:", np.array_equal(a["fidx"], b["fidx"]), len(a["fidx"]))
print("same equality rows:", abs(a["AFs"] - b["AFs"]).max() == 0, "same right sides:", np.array_equal(a["bFs"], b["bFs"]))
