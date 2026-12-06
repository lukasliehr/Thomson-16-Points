"""Table of the threshold scan of 29 November: for each run the complete levels and the thinned levels with the estimate of
the kept states (live states / probability) and its standard error over the four groups of seeds.

    python scantable.py REC NAME:BASE:THIN [NAME:BASE:THIN ...]

REC: rec/enum16.  BASE: folder of the complete levels, THIN: folder of the thinned levels (may be missing).
"""
import json
import os
import statistics
import sys

rec = sys.argv[1]
for spec in sys.argv[2:]:
    name, base, thin = (spec.split(":") + [""])[:3]
    out = []
    for k in range(4, 8):
        p = os.path.join(rec, base, f"level-L{k:02d}.json")
        if os.path.exists(p):
            r = json.load(open(p))
            out.append(f"L{k}: {r['kept_states']}")
    cost = []
    for k in range(8, 17):
        p = os.path.join(rec, thin, f"level-L{k:02d}.json") if thin else ""
        if not p or not os.path.exists(p):
            continue
        r = json.load(open(p))
        pr = r["thin_prob"]
        g = r.get("live_by_group", {})
        per = [4 * g.get(str(i), g.get(i, 0)) / pr for i in (1, 2, 3, 4)]
        est = r["kept_states"] / pr
        se = statistics.stdev(per) / 2 if len(per) == 4 else float("nan")
        out.append(f"L{k}: {est:,.0f} ± {se:,.0f} (live {r['kept_states']}, p {pr:.4g})")
        cost.append(f"L{k}: {r['n_solves']} solves, {r['cpu_h']:.1f} h" + (f" (degree {r['D2']}: {r['n_solves_D2']}, {r['cpu_h_D2']:.1f} h)" if "D2" in r else ""))
    print(f"{name}: " + "; ".join(out))
    if cost:
        print("      " + "; ".join(cost))
