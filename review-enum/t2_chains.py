"""Reviewer's tests T2 and T4 on point configurations (standard library only; own code, see rv.py).

    python3 t2_chains.py DATA_DIR RUN THETA KMAX CONFIGS.json [--probe] [--roots all|min]

T2 (chains).  For each configuration: its contact graph at THETA; then every chain of Section 3.3 on it is followed (every
first point, every choice of the next neighbour, and after a closing every current point for which the state is kept),
up to KMAX labelled points.  Each state met must be a kept state of the run (states-L<k>.jsonl), or its pattern must
contain a pattern with an excluding solve on record, or (closings only) the rule of the first point of least degree
must forbid it, which can only happen when the first point is not a point of least degree.  A state that is neither is
printed as HOLE.  A state whose pattern is excluded by a solve with a bound above the energy of the configuration is
printed as FALSE-EXCLUSION (the configuration lies in the cell of that pattern, provided all its inner products are at
most 19/25).

T4 (--probe).  The configuration itself against EVERY excluding solve on record: if the excluded pattern is a
sub-pattern of the contact graph of all 16 points (every point closed), the configuration lies in its cell, and the
recorded bound (safe = bound - E*) must not exceed the energy of the configuration minus E*.
"""
import collections
import json
import math
import os
import random
import sys

import rv

ESTAR = 92.911655302544943
args = [a for a in sys.argv[1:] if not a.startswith("--")]
data, run, theta, kmax, cfile = args[0], args[1], args[2], int(args[3]), args[4]
probe = "--probe" in sys.argv
roots_mode = "min" if "--roots" in sys.argv and sys.argv[sys.argv.index("--roots") + 1] == "min" else "all"
a_, b_ = theta.split("/")
TH = int(a_) / int(b_)
N = 16


def energy(X):
    return sum(1.0 / math.dist(X[i], X[j]) for i in range(N) for j in range(i + 1, N))


def gram(X):
    return [[sum(X[i][c] * X[j][c] for c in range(3)) for j in range(N)] for i in range(N)]


def contact(G):
    return [sum(1 << j for j in range(N) if j != i and G[i][j] >= TH) for i in range(N)]


xs, nrec = rv.load_xstore(os.path.join(data, "solves.jsonl"), theta)
print(f"{len(xs.pats)} excluded patterns on record for theta = {theta}")
Kcur = {}
for k in range(1, kmax + 1):
    ix = rv.Index()
    for k4, (n, adj, cl, v, root), jr in rv.load_states(os.path.join(data, run, f"states-L{k:02d}.jsonl")):
        ix.add(n, adj, rv.state_cols(n, cl, v, root), k4)
    Kcur[k] = ix


def abstract(Gc, phi, closed_c, v_c, root_c):
    pos = {w: i for i, w in enumerate(phi)}
    n = len(phi)
    adj = [sum(1 << pos[u] for u in rv.bits(Gc[w]) if u in pos) for w in phi]
    cl = sum(1 << pos[w] for w in rv.bits(closed_c))
    return n, adj, cl, (pos[v_c] if v_c >= 0 else -1), pos[root_c]


def chains(name, Gc, dE, inside):
    deg = [rv.popcount(g) for g in Gc]
    dmin = min(deg)
    res = collections.Counter()
    bad = []
    statesmet = collections.defaultdict(set)
    for root in range(N):
        legit = deg[root] == dmin
        if roots_mode == "min" and not legit:
            continue
        tag = "root of least degree" if legit else "root NOT of least degree"
        start = ((root,), 0, root, root)
        seen = set()
        todo = [start]
        while todo:
            phi, closed_c, v_c, r_c = todo.pop()
            keyc = (frozenset(phi), closed_c, v_c)
            if keyc in seen:
                continue
            seen.add(keyc)
            n, adj, cl, v, rt = abstract(Gc, phi, closed_c, v_c, r_c)
            k4 = Kcur[n].get(n, adj, rv.state_cols(n, cl, v, rt))
            if k4 is None:
                # only reached for the first state: successors are tested before they are queued
                res[(tag, "FIRST STATE NOT KEPT")] += 1
                bad.append((name, tag, "first", n))
                continue
            statesmet[(legit, n)].add(k4)
            res[(tag, f"kept states met")] += 1
            lab = 0
            for w in phi:
                lab |= 1 << w
            if v_c >= 0:
                free = Gc[v_c] & ~lab
                if free:
                    succ = [("ext", phi + (w,), closed_c, v_c) for w in rv.bits(free)]
                else:
                    if rv.wlog_forbids_closing(adj, cl, v, rt):
                        res[(tag, "closing forbidden by the rule of the first point")] += 1
                        if legit:
                            bad.append((name, tag, "RULE OF THE FIRST POINT FORBIDS A CLOSING ALTHOUGH THE ROOT HAS LEAST DEGREE", n))
                        continue
                    c2 = closed_c | (1 << v_c)
                    opn = [w for w in phi if not (c2 >> w) & 1]
                    succ = [("close", phi, c2, w) for w in opn] if opn else [("close", phi, c2, -1)]
            else:
                succ = [("ext", phi + (w,), closed_c, w) for w in range(N) if not (lab >> w) & 1] if n < N else []
            if succ and succ[0][0] == "ext" and n + 1 > kmax:
                continue
            anykept = False
            for kind, phi2, c2, v2 in succ:
                n2, adj2, cl2, vv2, rt2 = abstract(Gc, phi2, c2, v2, r_c)
                if Kcur[n2].get(n2, adj2, rv.state_cols(n2, cl2, vv2, rt2)) is not None:
                    anykept = True
                    todo.append((phi2, c2, v2, r_c))
                elif kind == "ext":
                    w = xs.witness(n2, adj2, cl2)
                    if w is None:
                        res[(tag, "ext: HOLE (neither kept nor excluded)")] += 1
                        bad.append((name, tag, "HOLE ext", n2, phi2))
                    else:
                        res[(tag, "ext: pattern excluded by a recorded solve")] += 1
                        if inside and w[0].rec["safe"] > dE + 1e-9:
                            res[(tag, "ext: FALSE-EXCLUSION")] += 1
                            bad.append((name, tag, "FALSE-EXCLUSION", w[0].key, w[0].rec["safe"], dE))
            if succ and succ[0][0] == "close" and not anykept:
                kind, phi2, c2, v2 = succ[0]
                n2, adj2, cl2, vv2, rt2 = abstract(Gc, phi2, c2, v2, r_c)
                w = xs.witness(n2, adj2, cl2)
                if w is None:
                    res[(tag, "close: HOLE (neither kept nor excluded)")] += 1
                    bad.append((name, tag, "HOLE close", n2, phi2, bin(c2)))
                else:
                    res[(tag, "close: pattern excluded by a recorded solve")] += 1
                    if inside and w[0].rec["safe"] > dE + 1e-9:
                        res[(tag, "close: FALSE-EXCLUSION")] += 1
                        bad.append((name, tag, "FALSE-EXCLUSION", w[0].key, w[0].rec["safe"], dE))
    return res, bad, statesmet


def probe_all(name, Gc, dE):
    """Every excluded pattern against the whole configuration (16 labelled points, every point closed)."""
    full = (1 << N) - 1
    degP = [rv.popcount(g) for g in Gc]
    viol, inside_n = [], 0
    for M in xs.pats:
        r = M.rec
        if not (r["safe"] > dE + 1e-9):
            continue
        img = rv.embed(M, N, Gc, full, degP)
        if img is not None:
            rv.check_embedding(M, N, Gc, full, img)
            inside_n += 1
            viol.append((name, M.key, r["D"], r["status"], r["safe"], dE, r["tag"]))
    return viol


conf = json.load(open(cfile))
items = [(f"minimum#{i}", m["X"]) for i, m in enumerate(conf.get("minima", []))] + \
        [(f"{s['kind']}#{i}", s["X"]) for i, s in enumerate(conf.get("snaps", []))]
allbad = []
for name, X in items:
    G = gram(X)
    E = energy(X)
    dE = E - ESTAR
    tm = max(G[i][j] for i in range(N) for j in range(i + 1, N))
    inside = tm <= 0.76
    Gc = contact(G)
    deg = sorted(rv.popcount(g) for g in Gc)
    near = min(abs(G[i][j] - TH) for i in range(N) for j in range(i + 1, N))
    line = f"{name}: E - E* = {dE:+.6f}, tmax = {tm:.4f}, {sum(deg) // 2} contact edges, degrees {dict(collections.Counter(deg))}, nearest pair to theta: {near:.4f}"
    # the same configuration with its points renumbered at random must give the same answer (test of this script)
    res, bad, met = chains(name, Gc, dE, inside)
    perm = list(range(N))
    random.Random(5).shuffle(perm)
    Gp = [0] * N
    for i in range(N):
        for j in rv.bits(Gc[i]):
            Gp[perm[i]] |= 1 << perm[j]
    res2, bad2, met2 = chains(name + " (renumbered)", Gp, dE, inside)
    same = {k: v for k, v in met.items()} == {k: v for k, v in met2.items()}
    print(line)
    print("    kept states met, by labelled points (root of least degree): " + ", ".join(f"{n}: {len(met[(True, n)])}" for n in range(1, kmax + 1)))
    if roots_mode == "all":
        print("    kept states met, by labelled points (other roots):         " + ", ".join(f"{n}: {len(met[(False, n)])}" for n in range(1, kmax + 1)))
    print("    " + "; ".join(f"{a} / {b}: {c}" for (a, b), c in sorted(res.items())))
    print(f"    renumbered copy gives the same sets of kept states: {same}; problems: {len(bad)} (renumbered: {len(bad2)})")
    allbad += bad
    if probe:
        viol = probe_all(name, Gc, dE) if inside else []
        print(f"    probe of all excluding solves with a bound above E - E*: {len(viol)} violations" + ("" if inside else " (not run: tmax > 0.76)"))
        allbad += [("PROBE",) + v for v in viol]
print(f"PROBLEMS: {len(allbad)}")
for b in allbad[:60]:
    print("   ", b)
