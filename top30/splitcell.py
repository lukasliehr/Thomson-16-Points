#!/usr/bin/env python3
"""Cut one cell in two along one pair (standard library only).

    python3 splitcell.py NAME I,J VALUE          (in top30/; NAME: cfg/NAME.json; VALUE: a fraction such as 2/5 or -0.0838)

Writes cfg/NAME-c<I>_<J>a.json (the pair I,J below VALUE) and cfg/NAME-c<I>_<J>b.json (above), everything else as in
NAME, and prints the two names.  The two cells together are the cell NAME.  Then: replace NAME by the two names in the
list of its cover (cover/candidate.txt, or try/acells.txt for a cell of another graph), run topstatus.py (the cover must
still be VERIFIED) and requeue.sh.  Which pair and where: see HANDOVER.md, "A cell that is not excluded".
"""
import json
import sys
from fractions import Fraction as F

name, pair, val = sys.argv[1], sys.argv[2], F(sys.argv[3])
c = json.load(open(f"cfg/{name}.json"))
key = pair if pair in c["pair_bounds"] else ",".join(reversed(pair.split(",")))
lo, hi = (F(str(x)) for x in c["pair_bounds"][key])
assert lo < val < hi, f"{val} is not inside the interval [{lo}, {hi}] of the pair {pair}"
for tag, (a, b) in (("a", (lo, val)), ("b", (val, hi))):
    d = json.loads(json.dumps(c))
    d["pair_bounds"][key] = [str(a), str(b)]
    d["name"] = f"{name}-c{pair.replace(',', '_')}{tag}"
    d.setdefault("meta", {})["note"] = f"{name} with the pair {pair} in [{a}, {b}]"
    json.dump(d, open(f"cfg/{d['name']}.json", "w"))
    print(d["name"])
