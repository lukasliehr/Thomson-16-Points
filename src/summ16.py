"""Table of the records of typed-bound solves (rec/*.json): bound - E*, corrected bound - E*, time, memory.
usage: summ16.py [RECDIR] [substring]"""
import sys, json, glob, os
d = sys.argv[1] if len(sys.argv) > 1 else "../rec"
sub = sys.argv[2] if len(sys.argv) > 2 else ""
rows = []
for f in sorted(glob.glob(os.path.join(d, "*.json"))):
    if sub not in f:
        continue
    try:
        r = json.load(open(f))
    except Exception:
        rows.append((os.path.basename(f)[:-5], "(running or failed)"))
        continue
    cpu = ""
    try:
        for line in open(f[:-5] + ".err"):
            if "User time" in line:
                cpu = f"{float(line.split(':')[1]):.0f}"
    except Exception:
        pass
    rows.append((r["name"], f"{r['status']:14s} it {r['iterations']:3d}  bound-E* {r['minus_ref']:+.6f}  safe-E* {r['safe_minus_ref']:+.6f}  "
                 f"primal-E* {r.get('primal_minus_ref', float('nan')):+.6f}  eqs {r['equations']:6d} psd {r['psd_scalar']:7d}  solve {r['solve_s']:7.0f}s cpu {cpu:>6s}s  rss {r['maxrss_mb'] / 1024:5.2f} GB"))
w = max(len(a) for a, _ in rows) if rows else 0
for a, b in rows:
    print(a.ljust(w), b)
