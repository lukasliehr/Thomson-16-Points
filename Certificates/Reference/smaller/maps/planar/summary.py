"""Summarize the stationary graph list independently of its insertion order."""
import gzip
import sys
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "reduction" / "graph"))
from triangulations import getkeys
from frontier import E
from filter import allowed


def rank(a, i):
    d = a[i].bit_count()
    l = [(a[j] & a[i]).bit_count() for j in E.bits(a[i])]
    return 100 * d + sum(k * k - 10 * k for k in l) // 2


def main():
    known = getkeys()
    samples = set()
    count = Counter()
    cells = Counter()
    degrees = Counter()
    no_four = set()
    filename = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "results/graphs.txt.gz"
    opener = gzip.open if filename.suffix == ".gz" else open
    last = ""
    with opener(filename, "rt") as source:
        for line in source:
            key = line.strip()
            assert key > last
            last = key
            m, h, n4 = allowed(key)
            if key in known:
                samples.add(known[key])
            if n4 == 0:
                no_four.add(known[key])
            n, a, _ = E.from_key(key)
            count[min(rank(a, i) for i in range(n))] += 1
            cells[h, m] += 1
            degrees[n4] += 1
    assert samples == set(range(25))
    assert no_four == {0, 4, 7, 12}
    print("Stationary graph keys", sum(count.values()))
    print("Sample indices", sorted(samples))
    print("Minimum degree five", sorted(no_four))
    print("Minimum score", sorted(count.items()))
    print("Degree-four vertex counts", sorted(degrees.items()))
    for h in (0, 1):
        print("Pentagons", h, "by contacts", [(m, cells[h, m]) for m in range(36, 43)])


if __name__ == "__main__":
    main()
