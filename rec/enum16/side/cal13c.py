"""Key list for the third instance of the check with 13 points: the patterns of level 13 at theta = 3/10 that degree 4
does not exclude, have no solve of degree 6 yet, are not among the next keys of the first instance, and have a bound of
degree 4 at or below E* - 0.025; lowest bound first (the patterns that the forecast keeps come first)."""
import json
S4 = {}
for l in open("rec/enum16/solves.jsonl"):
    r = json.loads(l)
    if r.get("theta") == "3/10" and r["D"] == 4 and r["n"] == 13 and r["tag"] == "L13:full" and r["st"] == "A":
        S4[r["key"]] = r["safe"]
done = set()
for f in ("enum/cal-P30-L13.jsonl", "enum/cal-P30-L13b.jsonl"):
    for l in open(f):
        done.add(json.loads(l)["key"])
lst1 = [l.split()[0] for l in open("enum/cal-P30-L13.txt")]
first = set(lst1[:24])                                      # the first instance is ended after 24 results
out = sorted((s, k) for k, s in S4.items() if k not in done and k not in first and s <= -0.025)
with open("enum/cal-P30-L13c.txt", "w") as f:
    for s, k in out:
        f.write(f"{k} {s:.6f}\n")
print(len(out), "keys:", [round(s, 4) for s, k in out])
