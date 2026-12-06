"""Margins of the solves of another degree on a sample: distribution of the corrected bound - E* among the excluded and
the kept, and solver statuses.  Usage: degmargins.py DEG.jsonl ..."""
import json, sys, statistics as st
for f in sys.argv[1:]:
    R = [json.loads(l) for l in open(f)]
    X = sorted(r["safe"] for r in R if r["st"] == "X" and r.get("note") != "inf" and r["safe"] is not None and r["b"] <= 10)
    inf = sum(1 for r in R if r["st"] == "X" and (r.get("note") == "inf" or r["b"] > 10))
    A = sorted(r["safe"] for r in R if r["st"] == "A")
    bad = sum(1 for r in R if not r["status"].startswith("Solved"))
    badX = sum(1 for r in R if not r["status"].startswith("Solved") and r["st"] == "X")
    t = sorted(r["wall_s"] for r in R); m = max(r["rss_mb"] for r in R)
    q = lambda v, p: v[min(len(v) - 1, int(p * len(v)))] if v else float("nan")
    print(f"{f}: {len(R)} solves; excluded {len(X) + inf} (infeasible or unbounded {inf}); kept {len(A)}; status other than Solved {bad} (of them excluded {badX})")
    if X:
        print(f"   excluded, corrected bound - E*: least {X[0]:.4f}, quartiles {q(X, .25):.4f} / {q(X, .5):.4f} / {q(X, .75):.4f}, largest {X[-1]:.3f}; below 1e-3: {sum(1 for x in X if x < 1e-3)}, below 1e-2: {sum(1 for x in X if x < 1e-2)}")
    if A:
        print(f"   kept, corrected bound - E*: " + ", ".join(f"{a:.4f}" for a in A))
    print(f"   time per solve: median {st.median(t):.0f} s, largest {t[-1]:.0f} s; largest memory {m / 1024:.1f} GB; CPU-h {sum(t) / 3600:.1f}")
