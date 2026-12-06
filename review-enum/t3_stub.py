"""Reviewer's test T3: the driver (src/enum16run.py) run with its combinatorial rules in place of the solver on a small
number of points, so that the LAST level (every point labelled: the special code of level 16) is reached; its kept
states are then checked with the reviewer's own code (rv.py) and the reviewer's own copy of the rules.

    python3 t3_stub.py SRC_DIR OUT_DIR NPTS [arguments of enum16run.py ...]

OUT_DIR must be outside the repository (the driver writes its files there).  Checked for every kept state s of every
level: (1) its pattern is not excluded by the rule (at the last level: with every point closed); (2) every chain step
from s leads to a kept state (closing: with some current point) or to a pattern that the rule excludes, or is forbidden
by the rule of the first point; (3) the first state is kept.  Printed: the graphs of the last level with every point
closed (the stand-in for the list F16).
"""
import json
import os
import shutil
import subprocess
import sys

import rv

src, out, NP = sys.argv[1], sys.argv[2], int(sys.argv[3])
extra = sys.argv[4:]
two = "--D2" in extra
mindeg = "--root-mindeg" in extra
assert "Extrapolation/N16" not in os.path.abspath(out) or "review-enum" in os.path.abspath(out)


def rule1(n, adj, cl):
    """Reviewer's copy of stub_excluded, written from its description."""
    for v in range(n):
        nb = list(rv.bits(adj[v]))
        d = len(nb)
        if d >= 6 or ((cl >> v) & 1 and d <= 2):
            return True
        for a in range(d):
            for b in range(a + 1, d):
                for c in range(b + 1, d):
                    x, y, z = nb[a], nb[b], nb[c]
                    if (adj[x] >> y) & 1 and (adj[x] >> z) & 1 and (adj[y] >> z) & 1:
                        return True
                    for e_ in range(c + 1, d):
                        q = [x, y, z, nb[e_]]
                        if all(not (adj[s] >> t) & 1 for s in q for t in q if s != t):
                            return True
    return False


def rule2(n, adj, cl):
    for v in range(n):
        if (cl >> v) & 1 and rv.popcount(adj[v]) == 3:
            for w in rv.bits(adj[v]):
                if (cl >> w) & 1 and rv.popcount(adj[w]) == 3:
                    return True
    return False


def excluded(n, adj, cl):
    if n == NP:
        cl = (1 << n) - 1
    return rule1(n, adj, cl) or (two and rule2(n, adj, cl))


shutil.rmtree(out, ignore_errors=True)
os.makedirs(out)
subprocess.run([sys.executable, "-B", os.path.join(src, "enum16run.py"), "--stub", "--work", out, "--rec", out, "--maxlevel", "99",
                "--npoints", str(NP)] + extra, check=True, stdout=open(os.path.join(out, "driver.log"), "w"), cwd=src)

K, Kcur, Knocur = {}, {}, {}
for k in range(1, NP + 1):
    p = os.path.join(out, f"states-L{k:02d}.jsonl")
    sts = rv.load_states(p) if os.path.exists(p) else []
    K[k] = sts
    ix, ixn = rv.Index(), rv.Index()
    for k4, (n, adj, cl, v, root), jr in sts:
        ix.add(n, adj, rv.state_cols(n, cl, v, root), k4)
        ixn.add(n, adj, rv.nocur_cols(n, cl, root), k4)
    assert ix.dups == 0
    Kcur[k], Knocur[k] = ix, ixn
assert Kcur[1].get(1, [0], rv.state_cols(1, 0, 0, 0)) is not None
holes = 0
for k in range(1, NP + 1):
    c = dict(kept=len(K[k]), close_kept=0, close_excl=0, close_wlog=0, ext_kept=0, ext_excl=0, allclosed=0)
    for k4, (n, adj, cl, v, root), jr in K[k]:
        if excluded(n, adj, cl):
            print("KEPT ALTHOUGH EXCLUDED BY THE RULE", k4)
            holes += 1
        if v < 0:
            c["allclosed"] += 1
        if v >= 0:
            if mindeg and rv.wlog_forbids_closing(adj, cl, v, root):
                c["close_wlog"] += 1
            else:
                cl2 = cl | (1 << v)
                if Knocur[k].get(n, adj, rv.nocur_cols(n, cl2, root)) is not None:
                    c["close_kept"] += 1
                elif excluded(n, adj, cl2):
                    c["close_excl"] += 1
                else:
                    print("HOLE close", k4)
                    holes += 1
        if k < NP:
            v2 = v if v >= 0 else n
            for S in rv.ext_sets(n, cl, v):
                adj2 = rv.extend(n, adj, S)
                if Kcur[k + 1].get(n + 1, adj2, rv.state_cols(n + 1, cl, v2, root)) is not None:
                    c["ext_kept"] += 1
                elif excluded(n + 1, adj2, cl):
                    c["ext_excl"] += 1
                else:
                    print("HOLE ext", k4, S)
                    holes += 1
    print(f"level {k}: {c}")
final = rv.Index()
for k4, (n, adj, cl, v, root), jr in K[NP]:
    if v < 0:
        final.add(n, adj, [0] * n, k4)
print(f"graphs of the last level with every point closed: {final.count}")
print(f"HOLES: {holes}")
