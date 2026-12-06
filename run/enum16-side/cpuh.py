"""Total of the recorded compute time of the enumeration task: solves (solves.jsonl), solves of other degrees
(deg*.jsonl), minimisations (orc*.jsonl).  Works from the work folder enum/ and from run/enum16-side/ (it then reads
rec/enum16/side/).  Times of one thread each, so the sum is CPU time."""
import collections
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SOLVES = next(x for x in (os.path.join(HERE, "..", "rec", "enum16", "solves.jsonl"),
                          os.path.join(HERE, "..", "..", "rec", "enum16", "solves.jsonl")) if os.path.exists(x))
SIDE = HERE if glob.glob(os.path.join(HERE, "deg*.jsonl")) else os.path.join(HERE, "..", "..", "rec", "enum16", "side")
tot = collections.Counter(); cnt = collections.Counter()
for l in open(SOLVES):
    r = json.loads(l)
    k = f"solves.jsonl D{r['D']} theta {r.get('theta', '2/5')}"
    tot[k] += r.get("wall_s") or (r.get("solve_s", 0) + r.get("build_s", 0)); cnt[k] += 1
for f in sorted(glob.glob(os.path.join(SIDE, "deg*.jsonl"))):
    for l in open(f):
        r = json.loads(l)
        k = "deg files (" + ("variant" if "-V-" in os.path.basename(f) else "as specified") + f", D{r['D']})"
        tot[k] += r.get("wall_s") or (r.get("solve_s", 0) + r.get("build_s", 0)); cnt[k] += 1
for f in sorted(glob.glob(os.path.join(SIDE, "orc*.jsonl"))):
    for l in open(f):
        r = json.loads(l)
        tot["orc files"] += r.get("time_s", 0); cnt["orc files"] += 1
s = 0
for k in sorted(tot):
    print(f"{k:45s} {cnt[k]:7d} records {tot[k] / 3600:8.1f} CPU-h"); s += tot[k]
print(f"{'in all':45s} {sum(cnt.values()):7d} records {s / 3600:8.1f} CPU-h")
