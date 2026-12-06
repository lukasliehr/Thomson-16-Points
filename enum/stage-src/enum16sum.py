"""Tables of a run of enum16run.py: one row per level, the solves by number of labelled points, and the comparison with
the sampler (enum16samp.py).  Floating point study; nothing here is a proof.

    python enum16sum.py levels RECDIR [RECDIR ...]         the table rows (level-L<k>.json) of one or several runs
    python enum16sum.py solves SOLVES.jsonl [THETA]        time, memory and outcome of the solves by size and degree
    python enum16sum.py sampler RECDIR SAMP.json           kept keys of a complete run against the keys met by the sampler
    python enum16sum.py sample RECDIR LEVEL N OUT.txt [seed]   a random sample of N kept states of a level: lines "pattern state group"
    python enum16sum.py compare SAMPLE.txt DEG.jsonl [ORC.jsonl]   the sampled states against solves of other degrees
                                                           (enum16deg.py) and least energies (enum16orc.py)
    python enum16sum.py least SAMPLE.txt ORC.jsonl [TOTAL]  shares of the sampled states by the least energy found in their cells;
                                                           with TOTAL (estimated number of kept states) the numbers within 0.10 and 0.17
    python enum16sum.py cross SAMPLE.txt DEG.jsonl ORC.jsonl [D]   the sampled states by least energy against the outcome at degree D
    python enum16sum.py status SOLVES.jsonl [THETA] [D]    solver statuses and margins of the decisions
    python enum16sum.py check SOLVES.jsonl THETA ORC.jsonl [...]   corrected bounds against least energies found in the same cells

Why a sample is enough for another degree.  A state is kept at a higher degree iff its own pattern is not excluded at that
degree (its predecessors have sub-patterns, and the bound is monotone).  So the family of a stronger bound is the part of
the degree-4 family whose patterns survive it, and a uniform sample of the degree-4 states gives its size.
"""
import collections
import glob
import json
import os
import statistics
import sys


def levels(recs):
    for rec in recs:
        rows = [json.load(open(f)) for f in sorted(glob.glob(os.path.join(rec, "level-L*.json")))]
        print(f"## {rec}")
        print("| level | parents | extensions | of which contain a stored pattern | candidate states | candidate patterns | kept states | (graph, closed, current) | "
              "patterns | graphs | solves | CPU-h | stored patterns | estimate of the kept states |")
        print("|" + "---|" * 14)
        for r in rows:
            est = ""
            if "thin_prob" in r:
                g = r.get("live_by_group", {})
                est = f"{r['estimate_states']:,.0f} (live {r['kept_states']}, probability {r['thin_prob']:.3g}; by seed group {list(g.values())})"
            cp = f"{r['cand_patterns']:,}" + (f" (live {r['cand_live']:,})" if "cand_live" in r else "")
            print(f"| {r['level']} | {r['parents']:,} | {r['table']:,} | {r['table_cover']:,} | {r['cand_states']:,} | {cp} | {r['kept_states']:,} | "
                  f"{r['kept_gcv']:,} | {r['kept_patterns']:,} | {r['kept_graphs']:,} | {r['n_solves']:,} | {r['cpu_h']:.2f} | {r['stored_live']:,} | {est} |")
        print()
        print("| level | decisions of the candidate patterns (kind, result, how) | solves (role, points, result) | open points of the kept states |")
        print("|---|---|---|---|")
        for r in rows:
            d = ", ".join(f"{k.replace('|', ' ')}: {v}" for k, v in r["decisions"].items())
            s = ", ".join(f"{k.replace('|', ' ')}: {v}" for k, v in r["solves"].items())
            o = ", ".join(f"{k}: {v}" for k, v in sorted(r["open_hist"].items(), key=lambda kv: int(kv[0])))
            print(f"| {r['level']} | {d} | {s} | {o} |")
        print()


def solves(path, theta="2/5"):
    by = collections.defaultdict(list)
    for l in open(path):
        try:
            r = json.loads(l)
        except Exception:                                   # noqa
            continue
        if r.get("theta", "2/5") != theta:
            continue
        by[(r["D"], r["n"])].append(r)
    print(f"solves with the contact threshold {theta}")
    print("| degree | labelled points | solves | not excluded | excluded | of which unbounded | status other than Solved | time per solve: median (s) | 90 % (s) | "
          "largest (s) | CPU-h | largest memory (GB) | equations |")
    print("|" + "---|" * 13)
    tot = 0.0
    for (D, n) in sorted(by):
        v = by[(D, n)]
        t = sorted(r["solve_s"] + r["build_s"] for r in v)
        nx = sum(1 for r in v if r["st"] == "X")
        unb = sum(1 for r in v if r["st"] == "X" and (r["b"] > 10 or r["note"] == "inf"))
        oth = sum(1 for r in v if not r["status"].startswith("Solved"))
        tot += sum(t)
        print(f"| {D} | {n} | {len(v):,} | {len(v) - nx:,} | {nx:,} | {unb:,} | {oth:,} | {statistics.median(t):.1f} | {t[int(0.9 * (len(t) - 1))]:.1f} | {t[-1]:.1f} | "
              f"{sum(t) / 3600:.2f} | {max(r['rss_mb'] for r in v) / 1024:.2f} | {max(r['eqs'] for r in v):,} |")
    print(f"\nall solves: {sum(len(v) for v in by.values()):,}, {tot / 3600:.1f} CPU-hours")
    # margins of the decisions
    xs = [r for v in by.values() for r in v]
    near = sum(1 for r in xs if abs(r["safe"]) < 1e-3)
    num = sum(1 for r in xs if r["st"] == "A" and r["note"] == "num")
    err = sum(1 for r in xs if r["note"] == "err")
    print(f"corrected bound within 1e-3 of E*: {near}; not excluded with a solver status other than Solved: {num}; errors: {err}")


def sampler(rec, samp):
    S = json.load(open(samp))["results"]
    print("kept keys of the run against the keys that the sampler met (levels g of the sampler: " + ", ".join(sorted(S)) + ")")
    for f in sorted(glob.glob(os.path.join(rec, "states-L*.jsonl"))):
        k = int(f[-8:-6])
        rows = [json.loads(l) for l in open(f)]
        if not rows:
            continue
        out = []
        for nm, fld in (("states", "k4"), ("gcv", "k3"), ("patterns", "k2"), ("graphs", "k1")):
            kept = {r[fld] for r in rows}
            parts = [f"{nm}: kept {len(kept)}"]
            for gl in sorted(S):
                met = set(S[gl][nm].get(str(k), []))
                parts.append(f"g={float(gl):.2f}: met {len(met)}, of which kept {len(met & kept)}")
            out.append("; ".join(parts))
        print(f"level {k}:\n   " + "\n   ".join(out))


def sample(rec, level, n, out, seed=0):
    import random
    rows = [json.loads(l) for l in open(os.path.join(rec, f"states-L{int(level):02d}.jsonl"))]
    rows.sort(key=lambda r: r["k4"])
    pick = rows if n >= len(rows) else random.Random(seed).sample(rows, n)
    with open(out, "w") as f:
        for r in pick:
            f.write(f"{r['k2']} {r['k4']} {r.get('g', 0)}\n")
    print(f"{len(pick)} of {len(rows)} kept states of level {level}; {len({r['k2'] for r in pick})} different patterns -> {out}")


def compare(samp, degfile, orcfile=None):
    st = [l.split() for l in open(samp) if l.strip()]
    deg = collections.defaultdict(dict)
    if os.path.exists(degfile):
        for l in open(degfile):
            try:
                r = json.loads(l)
            except Exception:                               # noqa
                continue
            deg[r["key"]][r["D"]] = r
    orc = {}
    if orcfile and os.path.exists(orcfile):
        for l in open(orcfile):
            r = json.loads(l)
            orc[r["key"]] = r["oracle"]
    n = int(st[0][0].split(".")[0])
    print(f"{samp}: {len(st)} sampled states with {n} labelled points, {len({x[0] for x in st})} patterns")
    if orc:
        got = [orc[x[0]] for x in st if x[0] in orc]
        low = sum(1 for o in got if o is not None and o <= 0.17)
        mid = sum(1 for o in got if o is not None and 0.17 < o <= 0.35)
        print(f"   least energy found in the cell (of {len(got)} states): within 0.17 of E*: {low} ({100 * low / max(len(got), 1):.0f} %), "
              f"0.17 to 0.35: {mid}, above or none found: {len(got) - low - mid}")
    for D in sorted({d for v in deg.values() for d in v}):
        got = [(x, deg[x[0]][D]) for x in st if D in deg.get(x[0], {})]
        if not got:
            continue
        nx = sum(1 for x, r in got if r["st"] == "X")
        grp = collections.defaultdict(lambda: [0, 0])
        for x, r in got:
            grp[x[2]][0] += 1
            grp[x[2]][1] += r["st"] == "X"
        t = sorted(r["solve_s"] + r["build_s"] for r in {r["key"]: r for _, r in got}.values())
        frac = nx / len(got)
        se = (frac * (1 - frac) / len(got)) ** 0.5
        lowx = sum(1 for x, r in got if r["st"] == "X" and orc.get(x[0]) is not None and orc[x[0]] <= 0.17)
        other = sum(1 for _, r in got if not r["status"].startswith("Solved"))
        print(f"   degree {D}: {len(got)} states solved ({len(t)} patterns), excluded {nx} = {100 * frac:.0f} % (+- {100 * se:.0f}); kept {len(got) - nx}; "
              f"by seed group (states, excluded): {dict((g, tuple(v)) for g, v in sorted(grp.items()))}; excluded although a configuration within 0.17 was found: {lowx}; "
              f"status other than Solved: {other}; time per solve: median {statistics.median(t):.0f} s, largest {t[-1]:.0f} s; "
              f"largest memory {max(r['rss_mb'] for _, r in got) / 1024:.1f} GB")


def least(listfile, orcfile, total=None):
    """Shares of the listed states by the least energy found in the cells of their patterns (enum16orc.py)."""
    st = [l.split() for l in open(listfile) if l.strip()]
    orc = {}
    for l in open(orcfile):
        r = json.loads(l)
        orc[r["key"]] = r["oracle"]
    got = [(x, orc[x[0]]) for x in st if x[0] in orc]
    cuts = [0.05, 0.10, 0.17, 0.25, 0.35]
    n = len(got)
    out = [f"{listfile}: {n} of {len(st)} states have a least energy"]
    cells = []
    for c in cuts:
        k = sum(1 for _, o in got if o is not None and o <= c)
        cells.append(f"{100 * k / max(n, 1):.1f} %")
    k = sum(1 for _, o in got if o is None or o > cuts[-1])
    none = sum(1 for _, o in got if o is None)
    cells.append(f"{100 * k / max(n, 1):.1f} %")
    out.append("   least energy found - E*:  <= 0.05 | <= 0.10 | <= 0.17 | <= 0.25 | <= 0.35 | above 0.35 or none found:  | " + " | ".join(cells)
               + f" |   (no configuration found in the cell: {none})")
    if total:
        for c in (0.10, 0.17):
            grp = collections.defaultdict(lambda: [0, 0])
            for x, o in got:
                g = x[2] if len(x) > 2 else "0"
                grp[g][0] += 1
                grp[g][1] += o is not None and o <= c
            k = sum(v[1] for v in grp.values())
            # the estimate is  total * k / n ;  its error from the four groups of seeds (each estimates a quarter)
            es = [4 * total * v[1] / max(n, 1) for g, v in sorted(grp.items())]
            m = sum(es) / max(len(es), 1)
            se = (sum((y - m) ** 2 for y in es) / max(len(es) - 1, 1) / max(len(es), 1)) ** 0.5 if len(es) > 1 else float("nan")
            out.append(f"   states with a configuration within {c:.2f} of E*: {k} of {n}; of {total:,.0f} kept states: {total * k / max(n, 1):,.0f} "
                       f"(spread of the seed groups: +- {se:,.0f}; by group {dict((g, v[1]) for g, v in sorted(grp.items()))})")
    print("\n".join(out))


def cross(samp, degfile, orcfile, D=6):
    """The sampled states by the least energy found in their cells, against the outcome of the solves of degree D."""
    st = [l.split() for l in open(samp) if l.strip()]
    deg, orc = {}, {}
    for l in open(degfile):
        try:
            r = json.loads(l)
        except Exception:                                   # noqa
            continue
        if r["D"] == D:
            deg[r["key"]] = r
    for l in open(orcfile):
        r = json.loads(l)
        orc[r["key"]] = r["oracle"]
    bins = [("<= 0.10", 0.10), ("0.10 to 0.17", 0.17), ("0.17 to 0.25", 0.25), ("0.25 to 0.35", 0.35), ("above 0.35", 1e9), ("none found", None)]
    tab = collections.OrderedDict((b[0], [0, 0]) for b in bins)
    kept = []
    for x in st:
        if x[0] not in deg or x[0] not in orc:
            continue
        o = orc[x[0]]
        name = "none found" if o is None else next(b[0] for b in bins if b[1] is not None and o <= b[1])
        tab[name][0] += 1
        tab[name][1] += deg[x[0]]["st"] == "X"
        if deg[x[0]]["st"] != "X":
            kept.append((o, deg[x[0]]["safe"]))
    print(f"{samp}, degree {D}: least energy found - E* : states, of which excluded |  " +
          " | ".join(f"{k}: {v[0]}, {v[1]}" for k, v in tab.items()))
    ko = sorted(o for o, _ in kept if o is not None)
    if kept:
        print(f"   kept at degree {D}: {len(kept)}; their least energies - E*: " + ", ".join(f"{o:.3f}" for o in ko) +
              f"; none found: {sum(1 for o, _ in kept if o is None)}; their corrected bounds - E*: " +
              ", ".join(f"{s:+.4f}" for _, s in sorted(kept, key=lambda t: (t[0] is None, t[0])) if s is not None))


def status(path, theta="2/5", D=4):
    """Solver statuses and margins of the solves of one degree and threshold."""
    xs = []
    for l in open(path):
        try:
            r = json.loads(l)
        except Exception:                                   # noqa
            continue
        if r.get("theta", "2/5") == theta and r["D"] == D:
            xs.append(r)
    print(f"{path}: {len(xs):,} solves of degree {D} with the threshold {theta}")
    A = [r for r in xs if r["st"] == "A"]
    X = [r for r in xs if r["st"] == "X"]
    An = [r for r in A if not r["status"].startswith("Solved")]
    Xn = [r for r in X if not r["status"].startswith("Solved")]
    print(f"   not excluded: {len(A):,}; of these with a status other than Solved: {len(An):,} "
          f"({dict(collections.Counter(r['status'].split('@')[0] for r in An))}); among those |primal - bound| > 1e-3: "
          f"{sum(1 for r in An if r.get('primal') is None or abs(r['primal'] - r['b']) > 1e-3)}, primal value above E* + 1e-4: "
          f"{sum(1 for r in An if r.get('primal') is not None and r['primal'] > 1e-4)}")
    print(f"   excluded: {len(X):,}; of these with a status other than Solved: {len(Xn):,} "
          f"({dict(collections.Counter(r['status'].split('@')[0] for r in Xn))}); among those corrected bound below E* + 1e-3: "
          f"{sum(1 for r in Xn if r['safe'] is not None and r['safe'] < 1e-3)}")
    print(f"   corrected bound within 1e-3 of E*: {sum(1 for r in xs if r['safe'] is not None and abs(r['safe']) < 1e-3):,} "
          f"(not excluded {sum(1 for r in A if r['safe'] is not None and abs(r['safe']) < 1e-3):,}, "
          f"excluded {sum(1 for r in X if r['safe'] is not None and abs(r['safe']) < 1e-3):,}); errors: {sum(1 for r in xs if r['note'] == 'err')}")
    by = collections.defaultdict(lambda: [0, 0])
    for r in xs:
        by[r["n"]][0] += 1
        by[r["n"]][1] += not r["status"].startswith("Solved")
    print("   share with a status other than Solved by labelled points: " + ", ".join(f"{n}: {100 * v[1] / v[0]:.0f} %" for n, v in sorted(by.items())))


def check(path, theta, orcfiles):
    """Bounds against least energies: no corrected bound may exceed the least energy found in the same cell."""
    orc = {}
    for f in orcfiles:
        if not os.path.exists(f):
            continue
        for l in open(f):
            r = json.loads(l)
            if r["oracle"] is not None:
                orc[r["key"]] = min(r["oracle"], orc.get(r["key"], 1e9))
    by = collections.defaultdict(lambda: [0, 0, 1e9, 0])
    for l in open(path):
        try:
            r = json.loads(l)
        except Exception:                                   # noqa
            continue
        if r.get("theta", "2/5") != theta or r["key"] not in orc or r.get("safe") is None:
            continue
        v = by[r["D"]]
        gap = orc[r["key"]] - r["safe"]
        v[0] += 1
        v[1] += gap < -1e-6
        v[2] = min(v[2], gap)
        v[3] += r["st"] == "X"
    for D, v in sorted(by.items()):
        print(f"{path}, threshold {theta}, degree {D}: {v[0]:,} solves on cells with a least energy ({v[3]:,} of them excluded); "
              f"corrected bound above the least energy found: {v[1]}; smallest (least energy - corrected bound): {v[2]:.4f}")


if __name__ == "__main__":
    if sys.argv[1] == "least":
        least(sys.argv[2], sys.argv[3], float(sys.argv[4]) if len(sys.argv) > 4 else None)
    elif sys.argv[1] == "status":
        status(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "2/5", int(sys.argv[4]) if len(sys.argv) > 4 else 4)
    elif sys.argv[1] == "check":
        check(sys.argv[2], sys.argv[3], sys.argv[4:])
    elif sys.argv[1] == "cross":
        cross(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]) if len(sys.argv) > 5 else 6)
    elif sys.argv[1] == "sample":
        sample(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], int(sys.argv[6]) if len(sys.argv) > 6 else 0)
    elif sys.argv[1] == "compare":
        compare(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
    elif sys.argv[1] == "levels":
        levels(sys.argv[2:])
    elif sys.argv[1] == "solves":
        solves(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "2/5")
    elif sys.argv[1] == "sampler":
        sampler(sys.argv[2], sys.argv[3])
