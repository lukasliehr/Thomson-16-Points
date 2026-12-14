"""Find interval witnesses by a sampled epigraph program at three products.
The final coefficients, intervals, and sign checks are verified by Lean."""

import io
import contextlib
import sys
import json
import concurrent.futures
import time
from pathlib import Path
from robust_probe import solve
from generate_pair import harmonics, curve, Q, orig, K


def one(lo, hi, name, depth=0):
    start = time.time()
    with contextlib.redirect_stdout(io.StringIO()):
        margin, d = solve(float(lo), float(hi), n=25, steps=5)
    print(name, str(lo), str(hi), round(margin, 5), d["c"], flush=True)
    if margin > 0:
        try:
            assert d["c"] >= Q(-1, 2)
            with contextlib.redirect_stdout(io.StringIO()):
                frozen = json.loads(json.dumps(d, default=str))
                d["c"] = Q(round(d["c"] * K), K)
                harmonics(d)
                _, p = curve(d, lo, hi)
                leaves = sum(
                    orig.verify(L)
                    for L in orig.layers(p, lo, hi, Q(9692, 8192), Q(6163, 8192))
                )
            print(
                "PASS",
                name,
                str(lo),
                str(hi),
                leaves,
                round(time.time() - start, 1),
                flush=True,
            )
            return [[name, str(lo), str(hi), frozen]]
        except (AssertionError, ValueError) as e:
            print("unresolved", name, str(e), flush=True)
    if depth < 6:
        mid = (lo + hi) / 2
        return one(lo, mid, name + "a", depth + 1) + one(mid, hi, name + "b", depth + 1)
    raise RuntimeError(f"No witness on [{lo},{hi}]")


def run(t):
    return one(Q(t[0]), Q(t[1]), "Band" + t[2])


if __name__ == "__main__":
    intervals = [
        ("-.15", "-.13", "A"),
        ("-.13", "-.08", "B"),
        ("-.08", "0", "C"),
        ("0", ".15", "D"),
        (".15", ".3", "E"),
        (".3", ".4", "F"),
        (".4", ".46", "G"),
        (".46", ".5001", "H"),
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as pool:
        result = [r for group in pool.map(run, intervals) for r in group]
    Path(sys.argv[1]).write_text(json.dumps(result, indent=2) + "\n")
