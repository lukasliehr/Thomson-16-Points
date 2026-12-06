"""Small local sub-patterns of kept states (combinatorics only).

    python patches.py SOLVES THETA D "5,6,7" OUT.txt STATES.jsonl [STATES.jsonl ...]

For every kept state of the files (states-L<k>.jsonl of a run) and every labelled point f of it: the sub-patterns on the
m points nearest to f (enum16.near_order: the "chain members" of enum16run.py with f as the focus), for the sizes m
given.  Written to OUT.txt: the distinct pattern keys that have no solve of degree D at the contact threshold THETA in
SOLVES yet, one per line with the number of states that contain it as such a patch.  They are solved with
src/enum16deg.py; run/enum16-side/d8cover.py then counts the states that contain an excluded one.
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "src"))
import enum16 as e                                          # noqa: E402

solves, theta, D = sys.argv[1], sys.argv[2], int(sys.argv[3])
sizes = [int(x) for x in sys.argv[4].split(",")]
out = sys.argv[5]
have = {}
for g in solves.split(","):
    for l in open(g):
        try:
            r = json.loads(l)
        except Exception:                                   # a line that is being written
            continue
        if r.get("theta", "2/5") == theta and r["D"] == D:
            have[r["key"]] = r["st"]
cnt = collections.Counter()
nstates = 0
seen = set()
for f in sys.argv[6:]:
    for l in open(f):
        k2 = json.loads(l)["k2"]
        nstates += 1
        if k2 in seen:
            continue
        seen.add(k2)
        n, adj, cl = e.pat_of_key(k2)
        mine = set()
        for foc in range(n):
            order = e.near_order(n, adj, cl, foc)
            for m in sizes:
                if m < n:
                    mm, a, c = e.sub(n, adj, cl, order[:m])
                    mine.add(e.pkey(mm, a, c))
        for k in mine:
            cnt[k] += 1
new = sorted(k for k in cnt if k not in have)
bysize = collections.Counter(int(k.split(".")[0]) for k in cnt)
newsize = collections.Counter(int(k.split(".")[0]) for k in new)
print(f"{nstates} states, {len(seen)} patterns; distinct patches by size: {dict(sorted(bysize.items()))}; "
      f"with a solve of degree {D} on record: {sum(1 for k in cnt if k in have)} (excluded: {sum(1 for k in cnt if have.get(k) == 'X')}); "
      f"to solve: {dict(sorted(newsize.items()))}")
with open(out, "w") as fo:
    for k in new:
        fo.write(f"{k} {cnt[k]}\n")
