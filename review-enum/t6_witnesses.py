"""Reviewer's test T6: the witnesses that the driver itself recorded (cands-L<k>.jsonl, how == "cover", field `by`).
For each: `by` must be a sub-pattern of the candidate pattern (rv.embed + rv.check_embedding), and `by` must have an
excluding solve on record or contain a pattern that has one.   python3 t6_witnesses.py DATA_DIR RUN THETA KMAX"""
import collections
import json
import os
import sys

import rv

data, run, theta, kmax = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
xs, nrec = rv.load_xstore(os.path.join(data, "solves.jsonl"), theta)
xkeys = {M.key: M for M in xs.pats}
tot = collections.Counter()
for k in range(1, kmax + 1):
    for line in open(os.path.join(data, run, f"cands-L{k:02d}.jsonl")):
        c = json.loads(line)
        if c["st"] == "X" and c["how"] in ("solve", "solve6"):
            tot[("own solve on record", c["k2"] in xkeys)] += 1
            if c["k2"] not in xkeys:
                print("NO EXCLUDING SOLVE ON RECORD FOR", k, c)
        if c["how"] != "cover":
            continue
        n, adj, cl = rv.pattern_of_key(c["k2"])
        if n == 16:
            cl = (1 << 16) - 1
        m, adjM, clM = rv.pattern_of_key(c["by"])
        M = rv.Pat(m, adjM, clM)
        img = rv.embed(M, n, adj, cl)
        if img is None:
            print("RECORDED WITNESS IS NOT A SUB-PATTERN:", k, c)
            tot["bad witness"] += 1
            continue
        rv.check_embedding(M, n, adj, cl, img)
        if c["by"] in xkeys:
            tot["witness with its own excluding solve"] += 1
        elif xs.witness(m, adjM, clM) is not None:
            tot["witness that contains a pattern with an excluding solve"] += 1
        else:
            print("WITNESS WITHOUT AN EXCLUDING SOLVE:", k, c)
            tot["witness without exclusion"] += 1
print(dict(tot))
