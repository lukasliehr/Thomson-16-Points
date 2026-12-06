"""What a filter at one level does to the levels above it, read off a thinned run (floating point records).

    python lineage.py RUNREC BASE VERDICTS.jsonl [LEVEL ...]

RUNREC: record folder of a thinned run (states-L<k>.jsonl with the live kept states).  VERDICTS: output of tqbatch.py on
the states of level BASE (key = pattern k2, safe = corrected bound minus E*; excluded if safe > 0.001).  For every live
kept state of a level above BASE the kept states of level BASE are found from which it descends inside the recorded
sets (by enum16.predecessors).  A state falls with the filter if one of these ancestors has an excluded pattern (its
pattern then contains an excluded sub-pattern).  States whose ancestors have no verdict yet are counted apart.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
import enum16 as e  # noqa: E402

rec, base, vf = sys.argv[1], int(sys.argv[2]), sys.argv[3]
levels = [int(x) for x in sys.argv[4:]]
V = {}
for line in open(vf):
    try:
        r = json.loads(line)
    except Exception:                                                   # noqa
        continue
    V[r["key"]] = r


def state_of(k4):
    n, adj, cols = e.from_key(k4)
    closed = sum(1 << i for i, c in enumerate(cols) if c & 1)
    v = next((i for i, c in enumerate(cols) if c & 2), -1)
    root = next(i for i, c in enumerate(cols) if c & 4)
    return (n, tuple(adj), closed, v, root)


S = {}
top = max(levels) if levels else base
for L in range(base, top + 1):
    f = os.path.join(rec, f"states-L{L:02d}.jsonl")
    S[L] = {}
    if os.path.exists(f):
        for line in open(f):
            r = json.loads(line)
            S[L][r["k4"]] = r["k2"]
nb = len(S[base])
pats = set(S[base].values())
have = [p for p in pats if p in V]
ex = [p for p in have if V[p]["safe"] > 1e-3]
print(f"level {base}: {nb} live kept states, {len(pats)} patterns; verdicts for {len(have)}, excluded {len(ex)} ({100 * len(ex) / max(1, len(have)):.0f} %)")
anc = {base: {k: {k} for k in S[base]}}
for L in range(base + 1, top + 1):
    anc[L] = {}
    for k4 in S[L]:
        st = state_of(k4)
        A = set()
        # predecessors: closing steps stay on the level, extension steps come from the level below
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
    n = len(S[L])
    if not n:
        continue
    none = sum(1 for k4 in S[L] if not anc[L][k4])
    dead = sum(1 for k4 in S[L] if any(S[base][a] in V and V[S[base][a]]["safe"] > 1e-3 for a in anc[L][k4]))
    undec = sum(1 for k4 in S[L] if anc[L][k4] and not any(S[base][a] in V and V[S[base][a]]["safe"] > 1e-3 for a in anc[L][k4])
                and any(S[base][a] not in V for a in anc[L][k4]))
    if L in levels or not levels:
        print(f"level {L}: {n} live kept states; fall with the filter: {dead} ({100 * dead / n:.0f} %); stay: {n - dead - undec - none}; "
              f"open (an ancestor without verdict): {undec}; no ancestor found in the records: {none}")
