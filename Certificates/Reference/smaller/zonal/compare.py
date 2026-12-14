"""Compare regenerated individual records to the exact replay files regardless
of search order. On another hardware/compiler, the new tree may differ. In
that case use --recheck to verify the new result independently instead."""

import argparse, gzip, hashlib, tempfile
from pathlib import Path
from certify import here, load, Proof, kernel, replay as check_flat
from branches import RANKS, MAGIC, DEPTH, replay as check_tree


def digests(flat, trees):
    out = {}
    for path in flat:
        for key, d, h, ranks, buf in load(path):
            assert key not in out
            out[key] = ("box", d, h, ranks, hashlib.sha256(buf).hexdigest())
    for path in trees:
        with gzip.open(path, "rb") as f:
            assert f.readline() == MAGIC
            while 1:
                line = f.readline()
                if not line:
                    break
                key = line.decode("ascii").strip()
                assert key not in out
                todo = 1
                H = hashlib.sha256()
                while todo:
                    t = f.read(1)
                    H.update(t)
                    if t[0] == 120:
                        todo -= 1
                        H.update(f.read(32 * sum(RANKS)))
                    else:
                        assert t[0] < 120
                        H.update(f.read(1))
                        todo += 1
                out[key] = ("tree", H.hexdigest())
    return out


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--recheck", action="store_true")
    a = p.parse_args()
    base = here.parent
    with gzip.open(base / "results/full-graphs.txt.gz", "rt") as f:
        graphs = set(f.read().split())
    top = set((base / "results/required-top.txt").read_text().split())
    flat = [a.out / "fast.gz"]
    trees = sorted((a.out / "trees").glob("*.gz"))
    if a.recheck:
        other = check_flat(flat, graphs) | top
        with tempfile.TemporaryDirectory() as tmp:
            proof = Proof(kernel(tmp), 5, DEPTH, True)
            for path in trees:
                check_tree(proof, path, other)
        assert not other
        print("PASS  new arithmetic replay")
        return
    original = digests(
        [here / "fast.gz", here / "additional.gz"],
        [
            here / (name + ".gz")
            for name in (
                "additional-trees",
                "additional-end",
                "second",
                "third",
                "fourth",
                "slabs",
                "g004",
                "g007",
            )
        ],
    )
    new = digests(flat, trees)
    assert original.keys() == new.keys() == graphs | top
    diff = sum(original[k] != new[k] for k in new)
    print("Records", len(new), "identical", len(new) - diff, "different", diff)
    if diff:
        raise SystemExit(
            "Regenerated witnesses differ. Use compare.py WORK --recheck for exact verification."
        )
    print("PASS  all regenerated records match the archived replay inputs.")


if __name__ == "__main__":
    main()
