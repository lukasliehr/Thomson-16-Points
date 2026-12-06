import json, glob
for f in sorted(glob.glob("u-*.json")):
    try:
        r = json.load(open(f))
    except Exception:
        continue
    print("%-36s %-24s it %3d b %+.6f safe %+.6f primal %+.6f lossid %.1e solve %6.1fs build %.1fs" % (f[2:-5], r["status"], r["iterations"], r["minus_ref"], r["safe_minus_ref"], r["primal_minus_ref"], r["loss_identity"], r["solve_s"], r["build_s"]))
