"""Patterns with N points that have a solve of degree 4 and of degree 6 on record: key, both corrected bounds."""
import json, sys
f, theta, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
S4, S6 = {}, {}
for line in open(f):
    try:
        r = json.loads(line)
    except Exception:
        continue
    if r.get("theta", "2/5") != theta or r.get("n") != n or "safe" not in r:
        continue
    (S4 if r["D"] == 4 else S6 if r["D"] == 6 else {})[r["key"]] = r
rows = sorted((S6[k]["safe"], k) for k in S6 if k in S4 and S6[k]["status"].startswith("Solved"))
print(len(rows), "patterns with both solves")
for s, k in rows[::max(1, len(rows) // 24)]:
    print(k, "deg4 %+.4f" % S4[k]["safe"], "deg6 %+.4f" % s, "%.0f s" % S6[k]["wall_s"], "%.1f GB" % (S6[k].get("rss_mb", 0) / 1024))
