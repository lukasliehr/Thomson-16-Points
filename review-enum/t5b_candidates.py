"""Reviewer's test T5b: the driver's numbers of candidate states and candidate patterns of a level (extensions that
contain no stored pattern, up to isomorphism of the state / of the pattern) against the reviewer's own count.

    python3 t5b_candidates.py DATA_DIR RUN THETA K START_OF_LEVEL_K+1 EXPECTED_STATES EXPECTED_PATTERNS

Isomorphism is decided by rv.Index (invariant + explicit bijection), not by the canonical keys under review.  If the
canonical keys merged two different states the driver's number would be smaller, if they split one state it would be
larger.
"""
import os
import sys
import time

import rv

data, run, theta, k, start, exp_s, exp_p = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
t0 = time.time()
xs, nrec = rv.load_xstore(os.path.join(data, "solves.jsonl"), theta, datemax=start)
sts = rv.load_states(os.path.join(data, run, f"states-L{k:02d}.jsonl"))
S_ix, P_ix = rv.Index(), rv.Index()
for k4, (n, adj, cl, v, root), jr in sts:
    v2 = v if v >= 0 else n
    for S in rv.ext_sets(n, cl, v):
        adj2 = rv.extend(n, adj, S)
        if xs.witness(n + 1, adj2, cl) is None:
            S_ix.add(n + 1, adj2, rv.state_cols(n + 1, cl, v2, root), 1)
            if n + 1 == 16:
                P_ix.add(n + 1, adj2, rv.pat_cols(n + 1, (1 << 16) - 1), 1)
            else:
                P_ix.add(n + 1, adj2, rv.pat_cols(n + 1, cl), 1)
print(f"level {k + 1}: candidate states {S_ix.count} (driver: {exp_s}), candidate patterns among the extensions {P_ix.count} (driver: {exp_p}); "
      f"EQUAL: {S_ix.count == exp_s and P_ix.count == exp_p}; {time.time() - t0:.0f} s")
