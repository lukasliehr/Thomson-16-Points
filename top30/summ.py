"""Table of the records in top30/rec (or another folder): bound - E*, corrected bound - E*, status, time, memory.
usage: summ.py [RECDIR] [substring]"""
import glob
import json
import os
import sys

d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "rec")
sub = sys.argv[2] if len(sys.argv) > 2 else ""
for f in sorted(glob.glob(os.path.join(d, "*.json")), key=os.path.getmtime):
    name = os.path.basename(f)[:-5]
    if sub not in name:
        continue
    try:
        r = json.load(open(f))
    except Exception:
        print(f"{name:58s} (running or failed)")
        continue
    mem = wall = ""
    try:
        for line in open(os.path.join(d, "..", "logs", name.replace(".sym", "") + ".err")):
            if "Maximum resident" in line:
                mem = f"{int(line.split(':')[1]) / 1048576:.1f} GB"
            if "Elapsed" in line:
                wall = line.strip().split()[-1]
    except Exception:
        pass
    g = lambda k, fmt: (fmt % r[k]) if k in r and r[k] is not None else "?"
    print(f"{name:58s} {str(r.get('status')):16s} it {g('iterations', '%3d')}  bound-E* {g('minus_ref', '%+.6f')}  safe-E* {g('safe_minus_ref', '%+.6f')}  "
          f"solve {g('solve_s', '%.0f')} s  eqs {r.get('equations', r.get('reduced_equations', '?'))}  psd {r.get('psd_scalar', '?')}  wall {wall}  {mem}")
