"""Kept patterns of a level against the least energy found in their cells, and against a solve of another degree."""
import sys, json, collections
sys.path.insert(0, ".")
import enum16 as e
enumdir = sys.argv[1]
sol = {}
for l in open(enumdir + "/../rec/enum16/solves.jsonl"):
    r = json.loads(l); sol[r["key"]] = r
for k in sys.argv[2:]:
    try:
        rows = [json.loads(l) for l in open(f"{enumdir}/orc-L{int(k):02d}.jsonl")]
    except Exception:
        continue
    if not rows: continue
    bins = [("<= 0.05", 0.05), ("0.05-0.10", 0.10), ("0.10-0.17", 0.17), ("0.17-0.25", 0.25), ("0.25-0.40", 0.40), ("0.40-1", 1.0), ("> 1", 1e9)]
    h = collections.Counter()
    for r in rows:
        o = r["oracle"]
        if o is None: h["none found"] += 1; continue
        for name, hi in bins:
            if o <= hi: h[name] += 1; break
    print(f"level {k}: {len(rows)} kept patterns; least energy found - E*: " + ", ".join(f"{name}: {h[name]}" for name, _ in bins) + f", none found: {h['none found']}")
    # by number of closed points
    by = collections.defaultdict(list)
    for r in rows: by[r["ncl"]].append(r["oracle"] if r["oracle"] is not None else 9.0)
    for nc in sorted(by):
        v = sorted(by[nc]); print(f"    {nc} closed: {len(v)} patterns, low (<= 0.17): {sum(1 for x in v if x <= 0.17)}, median {v[len(v)//2]:.3f}")
    # gap of the bound on the kept patterns with an own solve
    gaps = [(r["oracle"] - sol[r["key"]]["b"]) for r in rows if r["oracle"] is not None and r["key"] in sol]
    if gaps:
        gaps.sort(); print(f"    least energy found minus bound (patterns with an own solve, {len(gaps)}): median {gaps[len(gaps)//2]:.3f}, 90 %: {gaps[int(0.9*len(gaps))]:.3f}, largest {gaps[-1]:.3f}")
