import json
S4 = {}
for l in open("rec/enum16/solves.jsonl"):
    r = json.loads(l)
    if r.get("theta") == "3/10" and r["D"] == 4 and r["n"] == 13 and r["tag"] == "L13:full":
        S4[r["key"]] = r
D6 = {}
for f in ("enum/cal-P30-L13.jsonl", "enum/cal-P30-L13b.jsonl", "enum/cal-P30-L13c.jsonl", "enum/cal-P30-L13d.jsonl"):
    for l in open(f):
        r = json.loads(l); D6[r["key"]] = r
kept = {json.loads(l)["k2"] for l in open("rec/enum16/thinP30/states-L13.jsonl")}
lst1 = [l.split()[0] for l in open("enum/cal-P30-L13.txt")]
lst2 = [l.split()[0] for l in open("enum/cal-P30-L13b.txt")]
A = sorted((r["safe"], k) for k, r in S4.items() if r["st"] == "A")
print(len(S4), "full solves of degree 4 at 13 points;", len(A), "not excluded by degree 4;", len(kept), "kept patterns of level 13 (forecast)")
print("kept patterns with their degree-4 bound:", sorted(round(S4[k]["safe"], 4) for k in kept if k in S4), "missing:", len([k for k in kept if k not in S4]))
print("bound4, pos in list1 / list2, kept in forecast, degree-6 result")
for s, k in A:
    p1 = lst1.index(k) + 1 if k in lst1 else 0
    p2 = lst2.index(k) + 1 if k in lst2 else 0
    d = D6.get(k)
    res = "%s %+.4f %s" % (d["st"], d["safe"], d["status"][:10]) if d else "-"
    print("  %+.4f  list1 #%2d  list2 #%2d  kept %-5s  deg6: %s" % (s, p1, p2, k in kept, res))
