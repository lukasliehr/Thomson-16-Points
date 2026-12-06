"""Kept patterns of a level of a run with the bounds on record (floating point).

    python listpat.py THETA RUNREC LEVEL [MAX]

RUNREC: rec/enum16/<run>.  Prints the distinct pattern keys of states-L<LEVEL>.jsonl with the corrected bounds of degree
4 and 6 minus E* (and the wall times) from rec/enum16/solves.jsonl, sorted by the bound of degree 6.
"""
import json
import os
import sys

theta, rec, lev = sys.argv[1], sys.argv[2], int(sys.argv[3])
mx = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
S = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(rec)), "solves.jsonl")):
    try:
        r = json.loads(line)
    except Exception:                                                   # noqa
        continue
    if r.get("theta", "2/5") != theta or r["n"] != lev or "safe" not in r:
        continue
    S[(r["key"], r["D"])] = r
keys = list(dict.fromkeys(json.loads(x)["k2"] for x in open(os.path.join(rec, f"states-L{lev:02d}.jsonl"))))
print(f"level {lev}: {len(keys)} kept patterns; key, degree 4, degree 6 (corrected bound minus E*, wall time)")
rows = []
for k in keys:
    a, b = S.get((k, 4)), S.get((k, 6))
    rows.append((b["safe"] if b else 9.0, k, a, b))
for s, k, a, b in sorted(rows)[:mx]:
    fa = "%+.4f %4.0fs" % (a["safe"], a["wall_s"]) if a else "     -      "
    fb = "%+.4f %4.0fs" % (b["safe"], b["wall_s"]) if b else "     -      "
    print("  ", k, fa, "|", fb)
