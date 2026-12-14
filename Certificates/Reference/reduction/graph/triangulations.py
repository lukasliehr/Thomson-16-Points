"""Small independent enumeration of the all-cycle-link branch.
Each disk is the as-yet unfilled side of its simple boundary. The first central
vertex never occurs on any remaining disk. See the accompanying proof."""

from itertools import combinations
from functools import lru_cache
import sys
import json
from pathlib import Path
from collections import Counter
import time
from frontier import E, bits, Store, HERE

if not __debug__:
    raise RuntimeError("Run without -O")
N = 16


def full(a):
    if sum(b.bit_count() for b in a) != 84:
        return False
    for i, b in enumerate(a):
        if not 4 <= b.bit_count() <= 6:
            return False
        if any((b & a[j]).bit_count() != 2 for j in bits(b)):
            return False
        seen = b & -b
        while True:
            new = seen
            for j in bits(seen):
                new |= a[j] & b
            if new == seen:
                break
            seen = new
        if seen != b:
            return False
    return True


def start(d):
    # The vertex with index zero has degree d.
    return [
        [(1 << (d + 1)) - 2] + [1 | (1 << (i % d + 1)) | (1 << ((i - 2) % d + 1)) for i in range(1, d + 1)],
        [tuple(range(1, d + 1))],
    ]


@lru_cache(None)
def options(k, r):
    # A sequence of r interior fan neighbors. Integers are indices in P or -1 for a new vertex.
    out = []
    for h in range(min(r, k - 3) + 1):
        for choices in combinations(range(1, k - 2), h):
            for positions in combinations(range(r), h):
                row = [-1] * r
                for pos, j in zip(positions, choices):
                    row[pos] = j
                out.append((r - h, row))
    return out


def fill(a, disks, mind, answers, count):
    count[0] += 1
    n = len(a)
    if not disks:
        if n == N and all(row.bit_count() >= mind for row in a) and full(a):
            k = E.gkey(n, a)
            answers.add(k)
            count[1] += 1
        return
    deg = [b.bit_count() for b in a]
    occ = Counter(i for disk in disks for i in disk)
    if any(x > 6 or (x < mind and i not in occ) for i, x in enumerate(deg)):
        return
    u = max(occ, key=lambda i: (deg[i], -occ[i], -i))
    j = next(j for j, p in enumerate(disks) if u in p)
    poly = disks[j]
    k = len(poly)
    t = poly.index(u)
    P = poly[t + 1 :] + poly[:t]
    lower = max(0, mind - deg[u]) if occ[u] == 1 else 0
    for r in range(lower, 7 - deg[u]):
        for nr, row in options(k, r):
            if n + nr > N:
                continue
            b = a.copy() + [0] * nr
            more = disks[:j] + disks[j + 1 :]

            def add(i, j):
                if b[i] >> j & 1:
                    return False
                # A contact edge can have only its two facial triangles.
                b[i] |= 1 << j
                b[j] |= 1 << i
                if b[i].bit_count() > 6 or b[j].bit_count() > 6:
                    return False
                if (b[i] & b[j]).bit_count() > 2:
                    return False
                return True

            last = 0
            prev = n
            v = P[0]
            m = n
            for h in row + [k - 2]:
                if h == -1:
                    w = m
                    m += 1
                else:
                    w = P[h]
                if h != k - 2 and not add(u, w):
                    break
                if not (v < n and h == last + 1) and not add(v, w):
                    break
                if h != -1:
                    # P from the previous old vertex through w, back via the fan.
                    boundary = P[last : h + 1] + tuple(reversed(range(prev, m)))
                    if len(boundary) > 3:
                        more.append(boundary)
                    last = h
                    prev = m
                v = w
            else:
                fill(b, more, mind, answers, count)


def getkeys():
    files = [HERE.parent / "top30/cfg" / f"g{j:03}-whole.json" for j in range(25)]
    r = {}
    for j, f in enumerate(files):
        a = [0] * N
        for e, p in json.loads(f.read_text())["pair_bounds"].items():
            if p[0] == "3/10":
                i, h = map(int, e.split(","))
                a[i] |= 1 << h
                a[h] |= 1 << i
        r[E.gkey(N, a)] = j
    return r


if __name__ == "__main__":
    mind = int(sys.argv[1])
    assert mind in (4, 5)
    keys = set()
    count = [0, 0]
    t = time.time()
    fill(*start(6), mind, keys, count)
    print(
        "calls, completed disks", count, "time", round(time.time() - t, 2), "distinct", len(keys), flush=True
    )
    by4 = Counter()
    for k in keys:
        _, a, _ = E.from_key(k)
        by4[sum(b.bit_count() == 4 for b in a)] += 1
    print("by number of degree-four vertices", sorted(by4.items()))
    known = getkeys()
    print("sample graph indices", sorted(known[k] for k in keys & known.keys()))
    if mind == 5:
        assert {known[k] for k in keys} == {0, 12}
    if len(sys.argv) > 2:
        entries = dict(s.split() for s in Path(sys.argv[3]).read_text().splitlines())
        db = Store(Path(sys.argv[2]), entries)
        left = []
        for k in sorted(keys):
            n, a, _ = E.from_key(k)
            if not db.find(n, a, 65535):
                left.append(k)
        print("left after pattern witnesses", len(left), [known[k] for k in left if k in known])
        Path(sys.argv[4]).write_text("".join(k + "\n" for k in left))
