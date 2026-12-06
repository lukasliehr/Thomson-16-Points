"""Check of a forecast run against real solves of the second degree (floating point; nothing here is a certificate).

    python fcheck.py states REAL/states-Lk.jsonl FORE/states-Lk.jsonl
        live kept states of a level in a run with real solves of the second degree and in the forecast run with the
        same seeds: how many are the same, how many only in one of them.

    python fcheck.py margin SOLVES[,MORE.jsonl,...] THETA N MARGIN [D1 D2]
        patterns with N labelled points and threshold THETA that have a solve of both degrees (default 4 and 6) in
        SOLVES (rec/enum16/solves.jsonl; further files of solves, as written by side13.sh, after commas): outcome of
        degree D2 against the corrected bound of degree D1 minus E*, in bins, and the errors of the forecast rule
        "excluded when the bound of degree D1 is above E* + MARGIN".
"""
import json
import sys


def states(fa, fb):
    A = {json.loads(l)["k4"] for l in open(fa)}
    B = {json.loads(l)["k4"] for l in open(fb)}
    print(f"{fa}: {len(A)} live states; {fb}: {len(B)}; the same: {len(A & B)}; only the first: {len(A - B)}; only the second: {len(B - A)}")


def margin(f, theta, n, m, d1=4, d2=6):
    S1, S2 = {}, {}
    for g in f.split(","):
        for l in open(g):
            try:
                r = json.loads(l)
            except Exception:                               # a line that is being written
                continue
            kind = r["tag"].split(":")[-1]
            if r.get("theta", "2/5") != theta or r["n"] != n or not kind.startswith(("full", "deg")):
                continue
            if r["D"] == d1:
                S1[r["key"]] = r
            elif r["D"] == d2:
                S2[r["key"]] = r
    K = sorted(set(S1) & set(S2))
    print(f"theta {theta}, {n} labelled points: {len(S1)} patterns with a solve of degree {d1}, {len(S2)} of degree {d2}, {len(K)} with both")
    edges = [-9.0, -0.08, -0.06, -0.05, -0.04, -0.035, -0.03, -0.025, -0.02, -0.015, -0.01, -0.005, 1e-4, 9.0]
    print(f"   bound of degree {d1} minus E*      patterns   excluded by degree {d2}   kept by degree {d2}")
    for a, b in zip(edges, edges[1:]):
        X = sum(1 for k in K if a <= S1[k]["safe"] < b and S2[k]["st"] == "X")
        A = sum(1 for k in K if a <= S1[k]["safe"] < b and S2[k]["st"] == "A")
        if X + A:
            print(f"   [{a:+.4f}, {b:+.4f})          {X + A:6d}   {X:6d}                  {A:6d}")
    up = [k for k in K if S1[k]["safe"] > m]
    lo = [k for k in K if S1[k]["safe"] <= m]
    ua = sum(1 for k in up if S2[k]["st"] == "A")
    lx = sum(1 for k in lo if S2[k]["st"] == "X")
    print(f"   rule with margin {m}: above it {len(up)} patterns, of them kept by degree {d2}: {ua} (the forecast excludes them wrongly);")
    print(f"      at or below it {len(lo)} patterns, of them excluded by degree {d2}: {lx} (the forecast keeps them wrongly)")
    bad = sum(1 for k in K if not S2[k]["status"].startswith("Solved"))
    badA = sum(1 for k in K if not S2[k]["status"].startswith("Solved") and S2[k]["st"] == "A")
    t = sorted(S2[k]["wall_s"] for k in K)
    g = max(S2[k]["rss_mb"] for k in K) / 1024 if K else 0
    if K:
        print(f"   degree {d2}: status other than Solved {bad} (kept among them {badA}); median {t[len(t) // 2]:.0f} s, largest {t[-1]:.0f} s, {g:.1f} GB")


if __name__ == "__main__":
    if sys.argv[1] == "states":
        states(sys.argv[2], sys.argv[3])
    else:
        a = sys.argv
        margin(a[2], a[3], int(a[4]), float(a[5]), *(int(x) for x in a[6:8]))
