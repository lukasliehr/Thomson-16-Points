"""Does a store of excluded small patterns remove kept states of other runs?  (Floating point; a count, not a proof.)

    python d8cover.py SOLVES THETA D MAXN STATES.jsonl [STATES.jsonl ...]

Store: the patterns with at most MAXN labelled points that have an excluded solve (st "X") of degree D at the contact
threshold THETA in SOLVES (rec/enum16/solves.jsonl; further files after commas).  For each file of kept states
(states-L<k>.jsonl of a run): the number of states whose pattern contains a pattern of the store as a sub-pattern
(enum16.embeds).  Such a state is excluded in an enumeration that has these solves, and so are all its descendants;
a state that contains none stays reachable (its predecessors are sub-patterns of it).  So the share of the states of a
level that contain a stored pattern is the share by which that level shrinks, as far as this store goes: a run that
solves more small patterns with degree D (--small2-all) has a larger store, so the share is a lower estimate.

Used for the test of degree 8 on small patterns (run U30, 8.4 of STRATEGY.md):
    python3 run/enum16-side/d8cover.py rec/enum16/solves.jsonl 3/10 8 7 rec/enum16/P30/states-L07.jsonl rec/enum16/thinP30/states-L*.jsonl
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "src"))
import enum16 as e                                          # noqa: E402


def main():
    solves, theta, D, maxn = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    X, A = {}, set()
    for g in solves.split(","):
        for l in open(g):
            try:
                r = json.loads(l)
            except Exception:                               # a line that is being written
                continue
            if r.get("theta", "2/5") != theta or r["D"] != D or r["n"] > maxn:
                continue
            if r["st"] == "X":
                X[r["key"]] = r
            else:
                A.add(r["key"])
    store = sorted(X, key=lambda k: (int(k.split(".")[0]), k))
    pats = [e.pat_of_key(k) for k in store]
    bysize = collections.Counter(p[0] for p in pats)
    print(f"store: {len(store)} patterns excluded with degree {D} at theta {theta} (by labelled points: {dict(sorted(bysize.items()))}); "
          f"{len(A)} patterns of that size solved with degree {D} and not excluded")
    for f in sys.argv[5:]:
        rows = [json.loads(l) for l in open(f)]
        memo, hit, by = {}, 0, collections.Counter()
        for r in rows:
            k2 = r["k2"]
            if k2 not in memo:
                n, adj, cl = e.pat_of_key(k2)
                memo[k2] = -1
                for b, (m, adjM, clM) in enumerate(pats):
                    if e.embeds(m, adjM, clM, n, adj, cl):
                        memo[k2] = b
                        break
            if memo[k2] >= 0:
                hit += 1
                by[memo[k2]] += 1
        top = ", ".join(f"{store[b]} ({c})" for b, c in by.most_common(3))
        print(f"{f}: {len(rows)} kept states, {hit} contain a stored pattern ({100.0 * hit / max(1, len(rows)):.0f} %)" + (f"; most frequent: {top}" if top else ""))


if __name__ == "__main__":
    main()
