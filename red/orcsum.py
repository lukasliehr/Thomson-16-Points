"""Kept states by the least energy found in their cells (enum16orc.py), with the verdicts of a bound if given.

    python orcsum.py ORC.jsonl [VERDICTS.jsonl]
Shares of the patterns with a least energy (minus E*) below 0.01, 0.02, 0.03, 0.05, 0.10, 0.17; none found counts above."""
import json, sys
import numpy as np
R = {}
for line in open(sys.argv[1]):
    try:
        r = json.loads(line)
    except Exception:
        continue
    R[r["key"]] = r.get("oracle")
V = {}
if len(sys.argv) > 2:
    for line in open(sys.argv[2]):
        try:
            r = json.loads(line)
        except Exception:
            continue
        V[r["key"]] = r
n = len(R)
vals = np.array([v if v is not None else 9.0 for v in R.values()])
print(f"{sys.argv[1]}: {n} patterns; none found in {int((vals > 8).sum())}; median {np.median(vals):.3f}")
for th in (0.005, 0.01, 0.02, 0.03, 0.05, 0.10, 0.17, 0.35):
    line = f"   least energy within {th:5.3f} of E*: {int((vals <= th).sum()):4d} ({100 * (vals <= th).mean():5.1f} %)"
    if V:
        ks = [k for k, v in R.items() if (v if v is not None else 9.0) <= th and k in V]
        ex = sum(1 for k in ks if V[k]["safe"] > 1e-3)
        line += f"   with a verdict: {len(ks)}, excluded {ex}"
    print(line)
if V:
    ks = [k for k in R if k in V]
    print("   verdicts:", len(ks), "; excluded", sum(1 for k in ks if V[k]["safe"] > 1e-3))
    for k in ks:
        print("      ", k, "least %.4f" % (R[k] if R[k] is not None else 9.0), "bound %+.4f" % V[k]["b"], V[k]["status"], "safe %+.4f" % V[k]["safe"])
