"""Reviewer's test T3c: the driver (src/enum16run.py, unmodified, its stub rules replaced in memory) with rules chosen
so that DISCONNECTED graphs and graphs with points of different degrees survive to the last level, against the ground
truth of all labelled graphs on NPTS vertices.

    python3 -B t3c_custom.py SRC_DIR OUT_DIR NPTS RULESET [arguments of enum16run.py ...]

RULESET a:  first degree: a point with 4 or more neighbours, or a closed point with at most 1 neighbour;
            second degree: two neighbouring closed points with exactly 2 neighbours each.
RULESET b:  first degree: a point with 5 or more neighbours, or a closed point without neighbours, or a triangle;
            second degree: a closed point with exactly 1 neighbour whose neighbour is closed with exactly 3 neighbours.
All rules are monotone under sub-patterns (a closed point keeps its degree, edges and non-edges are preserved).
Ground truth: a graph is "not excluded" iff the pattern (graph, every point closed) is not excluded; by the chain
argument every such graph must be the graph of a kept state of the last level with every point closed.  The kept
states of all levels are also checked for closure under the chain steps as in t3_stub.py.
"""
import os
import shutil
import sys

sys.dont_write_bytecode = True
import rv

src, out, NP, ruleset = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
extra = sys.argv[5:]
two = "--D2" in extra
mindeg = "--root-mindeg" in extra
assert "Extrapolation/N16" not in os.path.abspath(out)


def a1(n, adj, cl):
    for v in range(n):
        d = rv.popcount(adj[v])
        if d >= 4 or ((cl >> v) & 1 and d <= 1):
            return True
    return False


def a2(n, adj, cl):
    for v in range(n):
        if (cl >> v) & 1 and rv.popcount(adj[v]) == 2:
            for w in rv.bits(adj[v]):
                if (cl >> w) & 1 and rv.popcount(adj[w]) == 2:
                    return True
    return False


def b1(n, adj, cl):
    for v in range(n):
        d = rv.popcount(adj[v])
        if d >= 5 or ((cl >> v) & 1 and d == 0):
            return True
        for w in rv.bits(adj[v]):
            if adj[v] & adj[w]:
                return True
    return False


def b2(n, adj, cl):
    for v in range(n):
        if (cl >> v) & 1 and rv.popcount(adj[v]) == 1:
            for w in rv.bits(adj[v]):
                if (cl >> w) & 1 and rv.popcount(adj[w]) == 3:
                    return True
    return False


R1, R2 = {"a": (a1, a2), "b": (b1, b2)}[ruleset]


def excluded(n, adj, cl):
    if n == NP:
        cl = (1 << n) - 1
    return R1(n, adj, cl) or (two and R2(n, adj, cl))


# ---- the driver, with its two rules replaced in memory
shutil.rmtree(out, ignore_errors=True)
os.makedirs(out)
sys.path.insert(0, src)
import enum16run as r                                       # noqa: E402
r.stub_excluded = lambda n, adj, cl: R1(n, list(adj), cl)
r.stub_excluded2 = lambda n, adj, cl: R2(n, list(adj), cl)
argv0 = sys.argv
sys.argv = ["enum16run.py", "--stub", "--work", out, "--rec", out, "--maxlevel", "99", "--npoints", str(NP)] + extra
so = sys.stdout
sys.stdout = open(os.path.join(out, "driver.log"), "w")
try:
    r.main()
finally:
    sys.stdout.close()
    sys.stdout = so
    sys.argv = argv0

# ---- closure of the kept states
K, Kcur, Knocur = {}, {}, {}
for k in range(1, NP + 1):
    p = os.path.join(out, f"states-L{k:02d}.jsonl")
    sts = rv.load_states(p) if os.path.exists(p) else []
    K[k] = sts
    ix, ixn = rv.Index(), rv.Index()
    for k4, (n, adj, cl, v, root), jr in sts:
        ix.add(n, adj, rv.state_cols(n, cl, v, root), k4)
        ixn.add(n, adj, rv.nocur_cols(n, cl, root), k4)
    Kcur[k], Knocur[k] = ix, ixn
holes = 0
if Kcur[1].get(1, [0], rv.state_cols(1, 0, 0, 0)) is None:
    print("THE FIRST STATE IS NOT KEPT")
    holes += 1
for k in range(1, NP + 1):
    c = dict(kept=len(K[k]), close_kept=0, close_excl=0, close_wlog=0, ext_kept=0, ext_excl=0, allclosed=0)
    for k4, (n, adj, cl, v, root), jr in K[k]:
        if excluded(n, adj, cl):
            print("KEPT ALTHOUGH EXCLUDED BY THE RULE", k4)
            holes += 1
        if v < 0:
            c["allclosed"] += 1
        else:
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

# ---- ground truth: all labelled graphs
pairs = [(i, j) for i in range(NP) for j in range(i + 1, NP)]
full = (1 << NP) - 1
truth = rv.Index()
nlab = ndis = 0
for mask in range(1 << len(pairs)):
    adj = [0] * NP
    for b, (i, j) in enumerate(pairs):
        if (mask >> b) & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    if excluded(NP, adj, full):
        continue
    nlab += 1
    truth.add(NP, adj, [0] * NP, mask)
drv = rv.Index()
for k4, (n, adj, cl, v, root), jr in K[NP]:
    if v < 0:
        drv.add(n, adj, [0] * n, k4)


def connected(adj):
    seen, todo = 1, [0]
    while todo:
        x = todo.pop()
        for y in rv.bits(adj[x] & ~seen):
            seen |= 1 << y
            todo.append(y)
    return seen == full


missing = extra_n = 0
irregular = 0
for inv, lst in truth.b.items():
    for adjB, colB, rankB, pl in lst:
        if not connected(adjB):
            ndis += 1
        if len({rv.popcount(a) for a in adjB}) > 1:
            irregular += 1
        if drv.get(NP, adjB, colB) is None:
            missing += 1
            print("NOT IN THE FINAL LIST OF THE DRIVER:", adjB)
for inv, lst in drv.b.items():
    for adjB, colB, rankB, pl in lst:
        if truth.get(NP, adjB, colB) is None:
            extra_n += 1
print(f"{NP} points, rules {ruleset}: {nlab} labelled graphs are not excluded, {truth.count} up to isomorphism ({ndis} of them disconnected, "
      f"{irregular} with points of different degrees); the driver's final list has {drv.count} graphs; missing from it: {missing}; "
      f"in it but excluded: {extra_n}; closure holes: {holes}")
