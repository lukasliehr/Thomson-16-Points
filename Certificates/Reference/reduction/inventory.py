"""Audit pause ledgers and prepare patterns for the finite graph search.
No trust in the floating margins. The list is a manifest, not proof of any SDP.
"""

from pathlib import Path
import json
from collections import Counter
import sys
import argparse

BASE = Path(__file__).resolve().parents[1]


def read(path):
    with open(path) as f:
        for line in f:
            yield json.loads(line)


def collect(root):
    sol = {
        (r["key"], r["D"])
        for r in read(root / "rec/enum16/solves.jsonl")
        if r.get("theta") == "3/10" and r["st"] == "X"
    }
    have = {(r["key"], r["D"]) for r in read(root / "cert/certall.jsonl") if r.get("proved") is True}
    redone = {(r["key"], r["D"]) for r in read(root / "cert/resolve.jsonl") if r.get("certified") is True}
    recorded = have | redone
    if not recorded <= sol:
        raise ValueError("inconsistent ledgers")
    print(
        f"{len(sol)} excluded key/degree pairs, {len(have)} certall, {len(redone)} resolve, "
        f"{len(have & redone)} overlap, {len(recorded)} total, {len(sol - recorded)} outstanding",
        file=sys.stderr,
    )
    print(
        "Outstanding by (size,degree)",
        sorted(Counter((int(k.split(".")[0]), d) for k, d in sol - recorded).items()),
        file=sys.stderr,
    )
    selected = {}
    for key, d in sorted(recorded):
        selected.setdefault(key, d)
    print("Distinct patterns", len(selected), file=sys.stderr)
    return selected


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("snapshot", type=Path, nargs="?", default=BASE.parent / "Thomson-16-Points")
    a = arg.parse_args()
    for k, d in collect(a.snapshot).items():
        print(k, d)
