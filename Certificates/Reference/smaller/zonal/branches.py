"""Check chord-interval branching certificates. Internal nodes split one
edge or nonedge between consecutive subintervals of the Bernstein table.
"""

from certify import Proof, kernel, U, intervals, here, Q
from pathlib import Path
import tempfile, sys, gzip, collections, argparse

RANKS = bytes([9, 3, 4, 3, 2])
DEPTH = 5
STEPS = 1 << DEPTH
FULL = bytes([0, STEPS]) * 120
MAGIC = b"N16-zonal-branches-1\n"


def slots_for(proof, key):
    if key.startswith("16."):
        return bytes(proof.ids[t] for _, t in intervals(key))
    sys.path.insert(0, str(here.parent / "top"))
    from remaining import domain

    cfg = domain(key)
    return bytes(
        proof.ids[tuple(map(Q, cfg["pair_bounds"][f"{i},{j}"]))] for i in range(16) for j in range(i + 1, 16)
    )


def verify_node(f, proof, slots, cuts, level, stats):
    x = f.read(1)[0]
    if x == 120:
        buf = f.read(32 * sum(RANKS))
        bound = proof.evaluate(slots, RANKS, buf, cuts)
        assert bound > U, (bound, level)
        stats["bound"] = min(stats["bound"], bound)
        stats["leaves"] += 1
        stats["depth"] = max(stats["depth"], level)
        return
    assert x < 120 and level < 256
    m = f.read(1)[0]
    i = 2 * x
    assert cuts[i] < m < cuts[i + 1]
    for j in [i + 1, i]:
        sub = cuts[:j] + bytes([m]) + cuts[j + 1 :]
        verify_node(f, proof, slots, sub, level + 1, stats)


def replay(proof, path, left):
    stats = collections.Counter()
    stats["bound"] = 1000
    with gzip.open(path, "rb") as f:
        assert f.readline() == MAGIC
        while 1:
            line = f.readline()
            if not line:
                break
            key = line.decode("ascii").strip()
            assert key in left
            slots = slots_for(proof, key)
            verify_node(f, proof, slots, FULL, 0, stats)
            left.remove(key)
            stats["graphs"] += 1
    print(
        path.name,
        "graphs",
        stats["graphs"],
        "leaves",
        stats["leaves"],
        "max depth",
        stats["depth"],
        "lowest floor in units of 1e-12",
        int(stats["bound"] * 10**12),
        "remaining",
        len(left),
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("proofs", nargs="+", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--emit", type=Path)
    a = parser.parse_args()
    with gzip.open(a.input, "rt") if a.input.suffix == ".gz" else a.input.open() as f:
        left = set(f.read().split())
    with tempfile.TemporaryDirectory() as tmp:
        proof = Proof(kernel(tmp), 5, DEPTH, any(k.startswith("g") for k in left))
        for p in a.proofs:
            replay(proof, p, left)
    text = "".join(k + "\n" for k in sorted(left))
    if a.emit:
        a.emit.write_bytes(gzip.compress(text.encode(), mtime=0))
    if a.check:
        with gzip.open(a.check, "rt") as f:
            assert text == f.read()
    print("PASS  remaining", len(left))
