"""What a filter at level BASE would do to the levels above it IF it excluded every pattern whose cell has a least
energy of at least T above E* (floating point records; a stand-in for verdicts that do not exist yet).

    python proxylin.py RUNREC BASE ORC.jsonl LEVEL [LEVEL ...] [-- VERDICTS.jsonl]

RUNREC: record folder of a thinned run (states-L<k>.jsonl with the live kept states).  ORC.jsonl: least energies of
the cells of the patterns of level BASE (src/enum16orc.py).  For every live kept state of a level above BASE the kept
states of level BASE from which it descends inside the recorded sets are found as in lineage.py, and M = the largest
least energy among these ancestors.  The state would fall with a filter that excludes all cells with least energy >= T
exactly if M >= T (its pattern then contains an excluded sub-pattern).  Printed: per level the quantiles of M and the
share of states with M >= T; with VERDICTS (output of tq3batch.py) the patterns that have a verdict, each with its
least energy and the number of live kept states of every level that descend from it.

This is NOT a bound: the least energy of a cell is found by a local minimiser from random starts, and no bound is
known to exclude all cells above a threshold.  The numbers say how much a filter could save at best.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
import enum16 as e  # noqa: E402

args = sys.argv[1:]
vf = None
if "--" in args:
    i = args.index("--")
    vf = args[i + 1]
    args = args[:i]
rec, base, of = args[0], int(args[1]), args[2]
levels = [int(x) for x in args[3:]]
O = {}
for line in open(of):
    try:
        r = json.loads(line)
    except Exception:                                                   # noqa
        continue
    O[r["key"]] = r.get("oracle")
V = {}
if vf:
    for line in open(vf):
        try:
            r = json.loads(line)
        except Exception:                                               # noqa
            continue
        V[r["key"]] = r


def state_of(k4):
    n, adj, cols = e.from_key(k4)
    closed = sum(1 << i for i, c in enumerate(cols) if c & 1)
    v = next((i for i, c in enumerate(cols) if c & 2), -1)
    root = next(i for i, c in enumerate(cols) if c & 4)
    return (n, tuple(adj), closed, v, root)


S = {}
top = max(levels)
for L in range(base, top + 1):
    f = os.path.join(rec, f"states-L{L:02d}.jsonl")
    S[L] = {}
    if os.path.exists(f):
        for line in open(f):
            r = json.loads(line)
            S[L][r["k4"]] = r["k2"]
pats = sorted(set(S[base].values()))
miss = [p for p in pats if O.get(p) is None]
vals = np.array([O[p] for p in pats if O.get(p) is not None])
print(f"level {base}: {len(S[base])} live kept states, {len(pats)} patterns; least energy known for {len(vals)}"
      f" (median {np.median(vals):.3f}); unknown: {len(miss)}")
anc = {base: {k: {k} for k in S[base]}}
for L in range(base + 1, top + 1):
    anc[L] = {}
    for k4 in S[L]:
        st = state_of(k4)
        A = set()
        seen, stack = {k4}, [st]
        while stack:
            s = stack.pop()
            for kind, kp, cp in e.predecessors(s):
                if kind == "c":
                    if kp in S[L] and kp not in seen:
                        seen.add(kp)
                        stack.append(cp)
                elif kp in anc[L - 1]:
                    A |= anc[L - 1][kp]
        anc[L][k4] = A
TH = (0.05, 0.08, 0.10, 0.12, 0.14, 0.17, 0.20, 0.25, 0.30)
print("share of the patterns of level %d with least energy >= T:" % base)
print("   T      " + "  ".join(f"{t:5.2f}" for t in TH))
print("   level %d" % base + "  ".join(f"{100 * (vals >= t).mean():4.0f}%" for t in TH))
print("share of the live kept states that descend from such a pattern (M >= T):")
M = {}
for L in levels:
    if not S[L]:
        continue
    m, na = [], 0
    for k4 in S[L]:
        a = [O.get(S[base][x]) for x in anc[L][k4]]
        a = [x for x in a if x is not None]
        if not a:
            na += 1
            continue
        m.append(max(a))
    m = np.array(m)
    M[L] = m
    print(f"   level {L:2d}" + "  ".join(f"{100 * (m >= t).mean():4.0f}%" for t in TH)
          + f"   ({len(m)} states, {na} without ancestor; ancestors per state {np.mean([len(anc[L][k]) for k in S[L]]):.2f};"
          f" M: quartiles {np.percentile(m, 25):.3f} {np.percentile(m, 50):.3f} {np.percentile(m, 75):.3f})")
# the smallest least energy among the ancestors as well: a state whose ancestors are ALL far above E*
print("share of the live kept states ALL of whose recorded ancestors have least energy >= T:")
for L in levels:
    if not S[L]:
        continue
    m = []
    for k4 in S[L]:
        a = [O.get(S[base][x]) for x in anc[L][k4]]
        a = [x for x in a if x is not None]
        if a:
            m.append(min(a))
    m = np.array(m)
    print(f"   level {L:2d}" + "  ".join(f"{100 * (m >= t).mean():4.0f}%" for t in TH))
if V:
    print("patterns of level %d with a verdict (least energy; value; status; live kept descendants per level):" % base)
    desc = {p: {L: 0 for L in levels} for p in pats}
    for L in levels:
        for k4 in S[L]:
            for p in {S[base][x] for x in anc[L][k4]}:
                desc[p][L] += 1
    tot = {L: len(S[L]) for L in levels}
    rows = sorted((p for p in pats if p in V), key=lambda p: -(O.get(p) or 9.0))
    for p in rows:
        r = V[p]
        h = r.get("hist") or []
        conv = [x[1] for x in h if x[0] in ("gap", "maxit")]
        print(f"   {p:34s} least {O.get(p) if O.get(p) is not None else float('nan'):.3f}  value {r['b']:+.4f}  safe {r['safe']:+.4f}"
              f"  {r['status']:14s} last converged {conv[-1] if conv else float('nan'):+.4f}  rounds {r['rounds']}  "
              + " ".join(f"L{L}:{desc[p][L]}" for L in levels))
    print("   all patterns: mean descendants per pattern " + " ".join(f"L{L}:{np.mean([desc[p][L] for p in pats]):.2f}" for L in levels)
          + "   totals " + " ".join(f"L{L}:{tot[L]}" for L in levels))
    # descendants per pattern by least-energy bin
    print("descendants per pattern by least energy of the pattern:")
    bins = [(0, 0.05), (0.05, 0.10), (0.10, 0.14), (0.14, 0.17), (0.17, 0.25), (0.25, 9)]
    for lo, hi in bins:
        ps = [p for p in pats if O.get(p) is not None and lo <= O[p] < hi]
        if ps:
            print(f"   [{lo:.2f}, {hi:.2f}): {len(ps):3d} patterns; mean descendants "
                  + " ".join(f"L{L}:{np.mean([desc[p][L] for p in ps]):.2f}" for L in levels))
