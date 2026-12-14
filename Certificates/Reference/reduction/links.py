"""Generate or check the possible contact links using small forbidden patterns."""

import argparse
from collections import Counter
import itertools
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "src"))
from enum16 import bits, pkey, pat_of_key, embeds, extend_state
from inventory import collect


def generate(keys):
    pats = sorted(
        [(pat_of_key(k), k) for k in keys if int(k.split(".")[0]) <= 9 and k.split(".")[1].count("1") <= 1],
        key=lambda u: (u[0][0], u[1]),
    )
    used = set()

    def blocked(n, a, b):
        for (m, x, c), k in pats:
            if m > n:
                break
            if (not c and not b) or (c and b):
                if embeds(m, x, c, n, a, b):
                    used.add(k)
                    return True
        return False

    current = {pkey(1, [0], 0)}
    links = []
    for n in range(1, 10):
        if n > 1:
            candidates = set()
            for k in sorted(current):
                _, a, _ = pat_of_key(k)
                x = next(i for i, row in enumerate(a) if row.bit_count() == n - 2)
                for s in range(1 << (n - 1)):
                    if s & (1 << x):
                        b = extend_state((n - 1, tuple(a), 0, 0, x), s)[1]
                        candidates.add(pkey(n, b, 0))
            current = {k for k in sorted(candidates) if not blocked(*pat_of_key(k))}
        prev = len(links)
        for k in sorted(current):
            _, a, _ = pat_of_key(k)
            x = next(i for i, row in enumerate(a) if row.bit_count() == n - 1)
            if not blocked(n, a, 1 << x):
                links.append(pkey(n, a, 1 << x))
        print(f"degree {n - 1}   open {len(current):2}   completed {len(links) - prev:2}")
    if current:
        raise ValueError("the open links did not exhaust")
    return sorted(links), {k: keys[k] for k in sorted(used)}


def describe(k):
    n, a, c = pat_of_key(k)
    x = next(bits(c))
    return " ".join(f"{i}{j}" for i, j in itertools.combinations(bits(a[x]), 2) if a[i] >> j & 1)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--make", type=Path, metavar="SNAPSHOT")
    args = p.parse_args()
    filename = HERE / "link-witnesses.txt"
    if args.make:
        ks = collect(args.make)
    else:
        ks = {a: int(b) for a, b in (s.split() for s in filename.read_text().splitlines())}
    links, used = generate(ks)
    if args.make:
        filename.write_text("".join(f"{k} {d}\n" for k, d in used.items()))
        (HERE / "links.txt").write_text("".join(f"{k}  {describe(k)}\n" for k in links))
    else:
        assert ks == used
        assert links == [l.split()[0] for l in (HERE / "links.txt").read_text().splitlines()]
    print(f"{len(links)} possible links from {len(used)} exclusions", sorted(Counter(used.values()).items()))
