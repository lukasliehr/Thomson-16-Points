"""Table of the records of symmetry-reduced solves (rec/*.sym.json).  usage: summsym.py [RECDIR] [substring]"""
import sys, json, glob, os
d = sys.argv[1] if len(sys.argv) > 1 else "../rec"
sub = sys.argv[2] if len(sys.argv) > 2 else ""
for f in sorted(glob.glob(os.path.join(d, "*.sym.json"))):
    if sub not in f:
        continue
    try:
        r = json.load(open(f))
    except Exception:
        print(os.path.basename(f)[:-9].ljust(34), "(running or failed)")
        continue
    print(f"{r['name']:34s} |G| {r['group_order']:2d} {r['status']:12s} it {r['iterations']:3d}  bound-E* {r['minus_ref']:+.3e}  dual-E* {r['dual_minus_ref']:+.3e}  "
          f"eqs {r['equations_reduced']:5d}/{r['equations_full']}  psd {r['psd_scalar_kept']:6d}  build {r['build_s']:5.0f}s solve {r['solve_s']:6.0f}s  rss {r['maxrss_mb'] / 1024:4.1f} GB")
