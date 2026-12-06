"""Ancestry of the live kept states of a thinned run of enum16run.py, and of the states of sample files.

    python anc.py BASEREC BASELEVEL THINREC [--root-mindeg] [SAMPLEFILE[:DEGFILE] ...]

For every state the chain of canonical predecessors (the rule of enum16run.py) is followed down to the complete level.
The *ancestor at level k* of a state is the state of that chain with k points that was made by adding a point: the
state whose hash decided whether the whole branch is live.  Printed: for each level, how many different ancestors the
live states have at each lower level and how large the largest branches are; the same for each sample file, and (with
a file of solves of degree 6) how the kept and the excluded states of the sample divide over the ancestors.
Combinatorial only: no solves, floating point nowhere.
"""
import collections
import json
import os
import sys

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "enum16.py"))]
import enum16 as e  # noqa: E402
from enum16est import Back, state_of_key  # noqa: E402



def canon_pred(B, st):
    be = bc = None
    for kind, kp, cp in B.preds(st):
        if not B.valid(kp, cp):
            continue
        if kind == "e":
            be = kp if be is None or kp < be else be
        else:
            bc = kp if bc is None or kp < bc else bc
    if be is not None:
        return "e", be
    return ("c", bc) if bc is not None else (None, None)


def ancestors(B, k4, base, memo):
    """{level: key of the ancestor made by an extension at that level}; the state itself counts for its own level."""
    if k4 in memo:
        return memo[k4]
    st = state_of_key(k4)
    n = st[0]
    if n <= base:
        out = {n: k4}
    else:
        kind, pk = canon_pred(B, st)
        assert kind is not None, k4
        out = dict(ancestors(B, pk, base, memo))
        if kind == "e":
            out[n] = k4          # made by adding a point: this state is the ancestor at its level
    memo[k4] = out
    return out


def describe(name, keys, B, base, memo, marks=None):
    if not keys:
        return
    L = state_of_key(keys[0])[0]
    A = [ancestors(B, k, base, memo) for k in keys]
    print(f"{name}: {len(keys)} states with {L} labelled points")
    for k in range(base, L + 1):
        c = collections.Counter(a[k] for a in A)
        top = sorted(c.values(), reverse=True)[:5]
        line = f"   ancestors at level {k}: {len(c)} different; largest branches {top}"
        if marks is not None:
            kept = collections.Counter(a[k] for a, m in zip(A, marks) if m)
            line += f"; the {sum(marks)} kept states lie in {len(kept)} of them"
        print(line)


if __name__ == "__main__":
    baserec, base, thinrec = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    rm = "--root-mindeg" in sys.argv
    rest = [a for a in sys.argv[4:] if a != "--root-mindeg"]
    exact = {json.loads(l)["k4"] for l in open(os.path.join(baserec, f"states-L{base:02d}.jsonl"))}
    B = Back(exact, base, rm)
    memo = {}
    for k in range(base + 1, 17):
        f = os.path.join(thinrec, f"states-L{k:02d}.jsonl")
        if not os.path.exists(f):
            continue
        keys = [json.loads(l)["k4"] for l in open(f)]
        describe(f"{thinrec}, live kept states", keys, B, base, memo)
        sys.stdout.flush()
    for a in rest:
        samp, _, degf = a.partition(":")
        rows = [l.split() for l in open(samp) if l.strip()]
        marks = None
        if degf:
            safe = {}
            for l in open(degf):
                r = json.loads(l)
                if r.get("D") != 6:
                    continue
                safe[r["key"]] = r["st"] == "X"          # the decision recorded by enum16deg.py (degree 6)
            marks = [not safe.get(r[0], False) for r in rows]
            if any(r[0] not in safe for r in rows):
                print(f"   ({sum(r[0] not in safe for r in rows)} states of {samp} without a solve in {degf})")
        describe(samp + (" with " + degf if degf else ""), [r[1] for r in rows], B, base, memo, marks)
        sys.stdout.flush()
