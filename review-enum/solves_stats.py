"""Reviewer's script: statistics of the solve records (provenance, statuses).  Standard library only.
usage: python3 solves_stats.py data/solves.jsonl 3/10"""
import collections
import json
import sys

path, theta = sys.argv[1], sys.argv[2]
bad = 0
recs = []
for line in open(path):
    try:
        r = json.loads(line)
    except Exception:
        bad += 1
        continue
    recs.append(r)
print("lines that do not parse:", bad, " records:", len(recs))
print("theta:", collections.Counter(r.get("theta", "<none>") for r in recs))
print("stub statuses:", sum(1 for r in recs if "stub" in str(r.get("status"))))
print("keys of a record:", sorted(recs[-1].keys()))
T = [r for r in recs if r.get("theta", "2/5") == theta]
print(f"--- theta = {theta}: {len(T)} records")
print("zonal:", collections.Counter(r.get("zonal") for r in T))
print("D:", collections.Counter(r.get("D") for r in T))
print("tol:", collections.Counter(r.get("tol") for r in T))
print("tag kinds:", collections.Counter((str(r.get("tag")).split(":")[1] if ":" in str(r.get("tag")) else str(r.get("tag"))[:12]) for r in T))
print("tag levels:", collections.Counter(str(r.get("tag")).split(":")[0] for r in T).most_common(40))
print("st/note by D:", sorted(collections.Counter((r.get("D"), r.get("st"), r.get("note")) for r in T).items(), key=str))
print("status (first word) by st:", sorted(collections.Counter((r.get("st"), str(r.get("status"))[:28]) for r in T).items(), key=str))
# consistency of st with classify
MARGIN = 1e-4
def classify(status, safe):
    if "PrimalInfeasible" in status:
        return "X", "inf"
    if status.startswith("Solved"):
        return ("X" if safe > MARGIN else "A"), "ok"
    if status.startswith("ERROR"):
        return "A", "err"
    if safe > MARGIN:
        return "X", "num"
    return "A", "num"
mism = [r for r in T if classify(r["status"], r["safe"]) != (r["st"], r["note"])]
print("records whose st/note differ from classify(status, safe):", len(mism))
for r in mism[:5]:
    print("   ", {k: r[k] for k in ("key", "D", "status", "safe", "st", "note", "tag")})
# duplicates with conflicting verdicts
by = collections.defaultdict(list)
for r in T:
    by[(r["key"], r["D"], r.get("zonal"))].append(r)
conf = {k: v for k, v in by.items() if len({x["st"] for x in v}) > 1}
print("patterns with several solves of the same degree:", sum(1 for v in by.values() if len(v) > 1), "; with conflicting verdicts:", len(conf))
for k, v in list(conf.items())[:10]:
    print("   ", k, [(x["st"], x["note"], x["status"][:16], round(x["safe"], 6), x.get("tag"), x.get("date")) for x in v])
# X at degree 4 but A at degree 6 (non-monotone in the degree)
d4 = {r["key"]: r for r in T if r["D"] == 4}
d6 = {r["key"]: r for r in T if r["D"] == 6}
odd = [k for k in d4 if k in d6 and d4[k]["st"] == "X" and d6[k]["st"] == "A"]
print("excluded at degree 4 but not at degree 6:", len(odd))
for k in odd[:10]:
    print("   ", k, d4[k]["status"][:20], d4[k]["safe"], "|", d6[k]["status"][:20], d6[k]["safe"])
X = [r for r in T if r["st"] == "X"]
print("excluding records:", len(X), " by note:", collections.Counter(r["note"] for r in X), " by n:", sorted(collections.Counter(r["n"] for r in X).items()))
print("excluding records with safe <= margin (rest on the status alone):", sum(1 for r in X if not r["safe"] > MARGIN),
      "; of them by status:", collections.Counter(r["status"][:28] for r in X if not r["safe"] > MARGIN))
print("smallest margins of 'ok' exclusions:", sorted(round(r["safe"], 7) for r in X if r["note"] == "ok")[:8])
print("'num' exclusions by status:", collections.Counter(r["status"][:28] for r in X if r["note"] == "num"))
print("'num' exclusions with safe < 1e-3:", sum(1 for r in X if r["note"] == "num" and r["safe"] < 1e-3))
print("dates:", min(r.get("date", "?") for r in T), "to", max(r.get("date", "?") for r in T))
