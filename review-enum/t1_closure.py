"""Reviewer's test T1: is the family of kept states of the run closed under the chain steps, up to recorded exclusions?

    python3 t1_closure.py DATA_DIR RUN THETA KMAX [K_FROM] [K_TO]

For every kept state s of the levels K_FROM..K_TO (files DATA_DIR/RUN/states-L<k>.jsonl) and every chain step from s
(Section 3.3 of STRATEGY.md, written again here from the mathematics):
   closing     s with its current point closed and SOME current point must be a kept state of the same level, or
   extension   s with one more point in contact with S (every S of the rule) must be a kept state of the next level
               (checked while the next level is <= KMAX),
or its pattern must contain a pattern with an excluding solve on record (theta, degree 4 or 6), as a sub-pattern in the
sense "cell of the larger pattern inside the cell of the smaller one"; or, for a closing, the rule of the first point of
least degree must forbid it.  Anything else is printed as HOLE.

Also checked: the first state (one point, not closed) is kept at level 1; no two kept states of a level are isomorphic;
no kept state contains a pattern that was excluded before the level ended (dates of the level ends from run.log).
"""
import collections
import json
import os
import sys
import time

import rv

data, run, theta, kmax = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
kfrom = int(sys.argv[5]) if len(sys.argv) > 5 else 1
kto = int(sys.argv[6]) if len(sys.argv) > 6 else kmax
t0 = time.time()

# end of each level, from the run log ("level k done"), as record dates
ends = {}
for line in open(os.path.join(data, "run.log")):
    p = line.split()
    if len(p) > 4 and p[2] == "level" and p[4] == "done:":
        ends[int(p[3])] = ("2026-" if p[0][:2] in ("11", "12") else "2027-") + p[0] + "T" + p[1]   # the log has no year
print("ends of the levels:", ends)

xs, nrec = rv.load_xstore(os.path.join(data, "solves.jsonl"), theta)
print(f"{nrec} solves on record for theta = {theta} at degree 4 or 6; {len(xs.pats)} excluded patterns; "
      f"by size {sorted(collections.Counter(M.m for M in xs.pats).items())}")

K, Kcur, Knocur = {}, {}, {}
for k in range(1, kmax + 1):
    sts = rv.load_states(os.path.join(data, run, f"states-L{k:02d}.jsonl"))
    K[k] = sts
    ix, ixn = rv.Index(), rv.Index()
    for k4, (n, adj, cl, v, root), jr in sts:
        assert n == k
        ix.add(n, adj, rv.state_cols(n, cl, v, root), k4)
        ixn.add(n, adj, rv.nocur_cols(n, cl, root), k4)
    Kcur[k], Knocur[k] = ix, ixn
    row = json.load(open(os.path.join(data, run, f"level-L{k:02d}.json")))
    print(f"level {k}: {len(sts)} kept states in the file (level file: {row['kept_states']}), {ix.count} classes up to isomorphism "
          f"({ix.dups} duplicates), {ixn.count} classes without the current point; sample_fraction {row.get('sample_fraction')} "
          f"thin {row.get('thin_q')}")
    assert len(sts) == row["kept_states"]

# the first state
assert Kcur[1].get(1, [0], rv.state_cols(1, 0, 0, 0)) is not None, "the first state is not kept at level 1"

NPTS = 16


def cellcl(n, cl):
    """The closed set that defines the cell: with all 16 points labelled there is no unlabelled point, every point is closed."""
    return (1 << n) - 1 if n == NPTS else cl


holes = []
infos = []
tot = collections.Counter()
for k in range(kfrom, kto + 1):
    cnt = collections.Counter()
    late_wit = 0
    for k4, (n, adj, cl, v, root), jr in K[k]:
        # consistency: a kept state must not contain a pattern excluded before the end of its level
        w = xs.witness(n, adj, cellcl(n, cl), datemax=ends.get(k))
        if w is not None:
            cnt["kept state contains a pattern excluded before the level ended"] += 1
            infos.append(("kept state contains a pattern excluded before its level ended (not a hole: keeping is safe; the master does not see solves of other runs made while it runs)", k, k4, w[0].key, w[0].rec["date"], w[0].rec["tag"]))
        if v >= 0:
            # ---- closing
            if rv.wlog_forbids_closing(adj, cl, v, root):
                cnt["close: forbidden by the rule of the first point"] += 1
            else:
                cl2 = cl | (1 << v)
                if Knocur[k].get(n, adj, rv.nocur_cols(n, cl2, root)) is not None:
                    cnt["close: kept"] += 1
                else:
                    w = xs.witness(n, adj, cellcl(n, cl2), must=v, datemax=ends.get(k)) or xs.witness(n, adj, cellcl(n, cl2), datemax=ends.get(k))
                    if w is not None:
                        cnt["close: excluded (witness)"] += 1
                    else:
                        w = xs.witness(n, adj, cellcl(n, cl2))
                        if w is not None:
                            cnt["close: excluded only by a solve made after the level"] += 1
                            late_wit += 1
                        else:
                            cnt["close: HOLE"] += 1
                            holes.append(("close", k, k4, None))
        # ---- extensions
        if k + 1 <= kmax:
            v2 = v if v >= 0 else n
            for S in rv.ext_sets(n, cl, v):
                adj2 = rv.extend(n, adj, S)
                if Kcur[k + 1].get(n + 1, adj2, rv.state_cols(n + 1, cl, v2, root)) is not None:
                    cnt["ext: kept"] += 1
                    continue
                w = xs.witness(n + 1, adj2, cellcl(n + 1, cl), must=n, datemax=ends.get(k + 1)) or xs.witness(n + 1, adj2, cellcl(n + 1, cl), datemax=ends.get(k + 1))
                if w is not None:
                    cnt["ext: excluded (witness)"] += 1
                    continue
                w = xs.witness(n + 1, adj2, cellcl(n + 1, cl))
                if w is not None:
                    cnt["ext: excluded only by a solve made after the level"] += 1
                else:
                    cnt["ext: HOLE"] += 1
                    holes.append(("ext", k, k4, S))
    print(f"level {k} ({time.time() - t0:.0f} s): " + "; ".join(f"{a}: {b}" for a, b in sorted(cnt.items())), flush=True)
    tot.update(cnt)
print("total: " + "; ".join(f"{a}: {b}" for a, b in sorted(tot.items())))
print(f"witness searches {xs.searches}, embedding tests {xs.tests}")
print(f"HOLES: {len(holes)}")
for h in holes[:50]:
    print("   ", h)
print(f"INFO items: {len(infos)}")
for h in infos[:20]:
    print("   ", h)
# the excluded patterns that this (first-fit) search used as witnesses: what the dropped steps rest on
used = [M for M in xs.pats if xs.hits[M.key]]
print(f"distinct excluded patterns used as witnesses: {len(used)}; by size {sorted(collections.Counter(M.m for M in used).items())}; "
      f"by degree and status of their solve {sorted(collections.Counter((M.rec['D'], M.rec['status'].split('@')[0]) for M in used).items())}; "
      f"smallest recorded margin {min((M.rec['safe'] for M in used), default=None)}")
