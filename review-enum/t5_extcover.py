"""Reviewer's test T5: the driver's count "extensions that contain a stored pattern" (computed by the compiled code of
src/enum16nb.py at the start of a level) against the reviewer's own count on the same extensions.

    python3 t5_extcover.py DATA_DIR RUN THETA K START_OF_LEVEL_K+1 EXPECTED_TABLE EXPECTED_COVER

For every kept state of level K and every contact set S of the rule: does the extension contain a pattern with an
excluding solve recorded before START (the moment at which the driver read the solves for level K+1)?  The search is
the reviewer's (rv.py), without the restriction to maps through the new point; every hit is checked by
rv.check_embedding.  The parents contain no such pattern (checked here too), so both counts must be EQUAL if the
compiled test neither misses nor invents a sub-pattern.
"""
import os
import sys
import time

import rv

data, run, theta, k, start, exp_table, exp_cover = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
t0 = time.time()
xs, nrec = rv.load_xstore(os.path.join(data, "solves.jsonl"), theta, datemax=start)
print(f"{len(xs.pats)} excluded patterns recorded up to {start}")
sts = rv.load_states(os.path.join(data, run, f"states-L{k:02d}.jsonl"))
table = cover = parents_cov = through_new = 0
for k4, (n, adj, cl, v, root), jr in sts:
    if xs.witness(n, adj, cl) is not None:
        parents_cov += 1
    for S in rv.ext_sets(n, cl, v):
        adj2 = rv.extend(n, adj, S)
        table += 1
        w = xs.witness(n + 1, adj2, cl)
        if w is not None:
            cover += 1
            if n in w[1]:
                through_new += 1
print(f"level {k} -> {k + 1}: {len(sts)} parents ({parents_cov} of them contain an excluded pattern), {table} extensions (driver: {exp_table}), "
      f"{cover} contain an excluded pattern (driver: {exp_cover}); of the witnesses found {through_new} use the new point; "
      f"EQUAL: {table == exp_table and cover == exp_cover}; {time.time() - t0:.0f} s")
