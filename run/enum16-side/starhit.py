"""Which kept states of a run are states of the candidate X* itself?  (Combinatorics only; no solve.)

    python starhit.py STAR.json FILE [FILE ...]

STAR.json: the keys written by  starchain.py --dump STAR.json  (the chain states that X* realizes; their patterns can
never be excluded by a valid bound, because X* lies in their cells).  FILE: a file of kept states of a run
(states-L<k>.jsonl: fields k4 and k2), or a file of solves (lines with "key" and "st": the patterns that are not
excluded, st "A", are counted), or a text file whose lines begin with a pattern key.  Printed for each file: the number
of states (patterns) and how many of them are states (patterns) of X*.
"""
import json
import sys

star = json.load(open(sys.argv[1]))
S = {k for v in star["states"].values() for k in v}
P = {k for v in star["patterns"].values() for k in v}
for f in sys.argv[2:]:
    k4s, k2s = [], []
    for l in open(f):
        l = l.strip()
        if not l:
            continue
        if l.startswith("{"):
            try:
                r = json.loads(l)
            except Exception:                               # a line that is being written
                continue
            if "k4" in r:
                k4s.append(r["k4"])
                k2s.append(r["k2"])
            elif r.get("st") == "A":
                k2s.append(r["key"])
        else:
            k2s.append(l.split()[0])
    hs = sum(1 for k in k4s if k in S)
    hp = [k for k in k2s if k in P]
    out = f"{f}: "
    if k4s:
        out += f"{len(k4s)} states, of them states of X*: {hs}; "
    out += f"{len(k2s)} patterns (with repetition), of them patterns of X*: {len(hp)}"
    print(out)
    for k in sorted(set(hp)):
        print("     ", k)
