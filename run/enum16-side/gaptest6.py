"""Experiment (floating point; nothing here is a certificate): in a run with two degrees, are the candidates that their
own solve of degree 6 excludes already excluded, by degree 6, on a sub-pattern with one or two points fewer, and does the
bound of degree 4 of that sub-pattern tell?  (The driver skips the chain members with n - 1 and n - 2 points for
candidates with 10 and more points: --gap-big 3.)

    python gaptest6.py run THINREC LEVEL OUT.jsonl [limit=40] [procs=8] [seed=0] [kept=limit]
    python gaptest6.py table THINREC LEVEL OUT.jsonl [SOLVES=THINREC/../solves.jsonl]

ENUM16_THETA must be the contact threshold of the run.  THINREC: record folder of a thinned run with --D2 6.  The
candidates of LEVEL that add a point (kind "ext" in cands-L<k>.jsonl) are rebuilt from the live kept states of
LEVEL - 1.  A sample of `limit` candidates that their own solve of degree 6 excluded (how "solve6"): the sub-patterns on
the n - 2 and the n - 1 points nearest to the new point are solved with degree 4 and with degree 6.  A sample of `kept`
candidates that a solve kept: the same sub-patterns with degree 4 only (degree 6 cannot exclude them: their cells contain
the cell of a pattern that is not excluded); they show how often a rule "degree 6 on a chain member whose bound of degree
4 is above E* + tau" would spend a solve for nothing.  Solves that are on record in SOLVES are not repeated.

table: what the rule would have done for tau = -0.02, -0.025, -0.03, -0.035, and the time of the solves with and without
it (the times of the solves as recorded; a wasted solve of degree 6 on a member of a kept candidate at the median time of
that size).
"""
import collections
import json
import os
import random
import statistics
import sys

_H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [d for d in (os.path.join(_H, "..", "src"), os.path.join(_H, "..", "..", "src")) if os.path.exists(os.path.join(d, "enum16.py"))]
import enum16 as e  # noqa: E402

THETA = os.environ.get("ENUM16_THETA", "2/5")


def rebuild(rec, L, want):
    """(canonical state, index of the new point) of the candidates `want` (pattern keys) of level L."""
    from enum16est import state_of_key
    out = {}
    for l in open(os.path.join(rec, f"states-L{L - 1:02d}.jsonl")):
        st = state_of_key(json.loads(l)["k4"])
        if st[3] < 0:
            continue
        n = st[0]
        for S in e.ext_sets(st):
            k4, cst, order = e.canon_state(e.extend_state(st, S), True)
            k2 = e.pkey(cst[0], cst[1], cst[2])
            if k2 in want and k2 not in out:
                out[k2] = (cst, order.index(n))
    return out


def members(cst, f):
    n, adj, cl = cst[0], cst[1], cst[2]
    order = e.near_order(n, adj, cl, f)
    return [(m, e.pkey(*e.sub(n, adj, cl, order[:m]))) for m in (n - 2, n - 1)]


def read_solves(files):
    S = {}
    for g in files:
        if not os.path.exists(g):
            continue
        for l in open(g):
            try:
                r = json.loads(l)
            except Exception:                               # a line that is being written
                continue
            if r.get("theta", "2/5") == THETA and "safe" in r:
                S[(r["key"], r["D"])] = r
    return S


def cands(rec, L):
    X, A = [], []
    for l in open(os.path.join(rec, f"cands-L{L:02d}.jsonl")):
        r = json.loads(l)
        if r["kind"] != "ext":
            continue
        if r["st"] == "X" and r["how"] == "solve6":
            X.append(r["k2"])
        elif r["st"] == "A" and r["how"] in ("solve", "solve6"):
            A.append(r["k2"])
    return sorted(set(X)), sorted(set(A))


def run(rec, L, dst, limit, procs, seed, nkept):
    import enum16solve as es
    X, A = cands(rec, L)
    rng = random.Random(seed)
    px = X if limit >= len(X) else rng.sample(X, limit)
    pa = A if nkept >= len(A) else rng.sample(A, nkept)
    built = rebuild(rec, L, set(px) | set(pa))
    print(f"level {L} at theta {THETA}: {len(X)} extensions excluded by their own solve of degree 6, {len(A)} kept by a solve; "
          f"sample {len(px)} and {len(pa)}, rebuilt {sum(1 for k in px if k in built)} and {sum(1 for k in pa if k in built)}", flush=True)
    have = read_solves([os.path.join(rec, "..", "solves.jsonl"), dst])
    tasks, info = [], collections.defaultdict(list)
    for k2 in px + pa:
        if k2 not in built:
            continue
        cst, f = built[k2]
        for m, sk in members(cst, f):
            for D in ((4, 6) if k2 in px else (4,)):
                info[(sk, D)].append((k2, m, "X" if k2 in px else "A"))
    with open(dst, "a") as fo:
        for (sk, D), who in sorted(info.items()):
            if (sk, D) in have:
                r = dict(have[(sk, D)])
                if "of" not in r:                           # a solve of the enumeration: copy it with the candidates it belongs to
                    r["of"], r["src"] = who, "record"
                    fo.write(json.dumps(r) + "\n")
            else:
                tasks.append((sk, D, 12, 1e-8, f"gap6:{D}"))
        fo.flush()
        tasks.sort(key=lambda t: (t[1], int(t[0].split(".")[0])))       # the small solves first
        print(f"{len(info)} sub-pattern solves wanted, {len(info) - len(tasks)} on record, {len(tasks)} to do", flush=True)
        try:
            os.nice(19)
        except Exception:                                               # noqa
            pass
        import multiprocessing as mp
        with mp.get_context("spawn").Pool(procs, initializer=es.init_worker, maxtasksperchild=8) as pool:
            for r in pool.imap_unordered(es.solve, tasks):
                r["of"] = info[(r["key"], r["D"])]
                fo.write(json.dumps(r) + "\n")
                fo.flush()
    print("done", flush=True)


def table(rec, L, dst, solves):
    S = read_solves([solves])
    G = {}
    for l in open(dst):
        try:
            r = json.loads(l)
        except Exception:
            continue
        G[(r["key"], r["D"])] = r
    mem = collections.defaultdict(dict)                     # candidate -> m -> {4: rec, 6: rec}
    kind = {}
    for (sk, D), r in G.items():
        for k2, m, what in r["of"]:
            mem[k2].setdefault(m, {})[D] = r
            kind[k2] = what
    n = L
    med6 = {}
    for m in (n - 2, n - 1):
        w = [r["wall_s"] for (sk, D), r in G.items() if D == 6 and r["n"] == m and r.get("src") != "record"]
        w = w or [r["wall_s"] for (sk, D), r in S.items() if D == 6 and r["n"] == m]
        med6[m] = statistics.median(w) if w else float("nan")
    full = lambda k2, D: S.get((k2, D))                     # noqa: E731
    XS = sorted(k for k in mem if kind[k] == "X" and all(4 in mem[k].get(m, {}) and 6 in mem[k].get(m, {}) for m in (n - 2, n - 1)))
    AS = sorted(k for k in mem if kind[k] == "A" and all(4 in mem[k].get(m, {}) for m in (n - 2, n - 1)))
    print(f"level {L}, theta {THETA}: {len(XS)} excluded candidates and {len(AS)} kept candidates with all their solves")
    if not XS:
        return
    a = sum(1 for k in XS if mem[k][n - 2][6]["st"] == "X")
    b = sum(1 for k in XS if mem[k][n - 2][6]["st"] != "X" and mem[k][n - 1][6]["st"] == "X")
    print(f"  excluded by degree 6 with {n - 2} points: {a}; with {n - 1} but not {n - 2}: {b}; only with all {n}: {len(XS) - a - b}")
    print(f"  median time of a solve of degree 6: {n - 2} points {med6[n - 2]:.0f} s, {n - 1} points {med6[n - 1]:.0f} s")
    edges = [-9.0, -0.06, -0.05, -0.04, -0.035, -0.03, -0.025, -0.02, -0.015, -0.01, 9.0]
    for m in (n - 2, n - 1):
        print(f"  members with {m} points of the excluded candidates: bound of degree 4 minus E*: members, excluded by degree 6")
        for lo, hi in zip(edges, edges[1:]):
            R = [mem[k][m] for k in XS if lo <= mem[k][m][4]["safe"] < hi]
            if R:
                print(f"     [{lo:+.3f}, {hi:+.3f}): {len(R):4d} {sum(1 for r in R if r[6]['st'] == 'X'):4d}")
        R = [mem[k][m][4]["safe"] for k in AS]
        if R:
            print(f"  members with {m} points of the kept candidates: bound of degree 4 minus E* above -0.02: {sum(1 for x in R if x > -0.02)}, "
                  f"above -0.025: {sum(1 for x in R if x > -0.025)}, above -0.03: {sum(1 for x in R if x > -0.03)}, above -0.035: {sum(1 for x in R if x > -0.035)} of {len(R)}")
    print("  rule: the members in turn; degree 4; if its bound is above E* + tau, degree 6 on the member; then the candidate itself")
    for tau in (-0.02, -0.025, -0.03, -0.035, -0.045):
        base = new = 0.0
        saved = fired = wasted = 0
        okx = 0
        for k in XS:
            f4, f6 = full(k, 4), full(k, 6)
            if f4 is None or f6 is None:
                continue
            okx += 1
            own = f4["wall_s"] + f6["wall_s"]
            base += own
            t, done = 0.0, False
            for m in (n - 2, n - 1):
                t += mem[k][m][4]["wall_s"]
                if mem[k][m][4]["st"] == "X":               # degree 4 excludes the member already
                    done = True
                    break
                if mem[k][m][4]["safe"] > tau:
                    fired += 1
                    t += mem[k][m][6]["wall_s"]
                    if mem[k][m][6]["st"] == "X":
                        done = True
                        break
                    wasted += 1
            if done:
                saved += 1
            else:
                t += own
            new += t
        basea = newa = 0.0
        fa = 0
        oka = 0
        for k in AS:
            f4, f6 = full(k, 4), full(k, 6)
            if f4 is None:
                continue
            oka += 1
            own = f4["wall_s"] + (f6["wall_s"] if f6 else 0.0)
            basea += own
            t = own
            for m in (n - 2, n - 1):
                t += mem[k][m][4]["wall_s"]
                if mem[k][m][4]["safe"] > tau:
                    fa += 1
                    t += med6[m]
            newa += t
        if not okx:
            continue
        print(f"     tau {tau:+.3f}: excluded candidates ({okx}): decided by a member {saved}, solves of degree 6 on members {fired} (for nothing {wasted}), "
              f"time {new / 3600:.2f} h against {base / 3600:.2f} h;  kept candidates ({oka}): solves of degree 6 for nothing {fa}, time {newa / 3600:.2f} h against {basea / 3600:.2f} h")
        if oka:
            # weight: the sample of kept candidates stands for all kept candidates, the sample of excluded ones for all excluded ones
            X, A = cands(rec, L)
            wx, wa = len(X) / okx, len(A) / oka
            print(f"          whole level (weights {wx:.1f} and {wa:.1f}): {(wx * new + wa * newa) / 3600:.1f} h against {(wx * base + wa * basea) / 3600:.1f} h")


if __name__ == "__main__":
    a = sys.argv
    if a[1] == "run":
        lim = int(a[5]) if len(a) > 5 else 40
        run(a[2], int(a[3]), a[4], lim, int(a[6]) if len(a) > 6 else 8, int(a[7]) if len(a) > 7 else 0, int(a[8]) if len(a) > 8 else lim)
    else:
        table(a[2], int(a[3]), a[4], a[5] if len(a) > 5 else os.path.join(a[2], "..", "solves.jsonl"))
