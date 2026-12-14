"""Independently prove the box unions by finite-domain elimination.
No shell intermediates or project modules are imported.
"""

from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError("Assertions required")
top = Path("top30")
indices = list(combinations(range(16), 2))


def lines(path):
    return [l.split()[0] for l in path.read_text().splitlines() if l.strip()]


def read(path):
    data = json.loads(path.read_text())
    assert data["class_sizes"] == [1] * 16
    bounds = data["pair_bounds"]
    assert len(bounds) == 120
    b = tuple(tuple(map(Q, bounds[f"{i},{j}"])) for i, j in indices)
    assert all(lo < hi for lo, hi in b)
    return b


def cfg(k):
    return read(top / "cfg" / (k + ".json"))


def images(W):
    a = [[None] * 16 for _ in range(16)]
    for (i, j), val in zip(indices, W):
        assert val in ((Q(3, 10), Q(19, 25)), (-1, Q(3, 10)))
        a[i][j] = a[j][i] = val[0] > 0
    d = [row.count(True) for row in a]

    # Choose the next vertex with fewest compatible destinations.
    def visit(placed, avail):
        if not avail:
            h = [placed[i] for i in range(16)]
            assert sorted(h) == list(range(16))
            assert all(a[i][j] == a[h[i]][h[j]] for i, j in indices)
            yield tuple(indices.index(tuple(sorted((h[i], h[j])))) for i, j in indices)
            return
        cs = {
            i: [x for x in avail if d[x] == d[i] and all(a[x][h] == a[i][j] for j, h in placed.items())]
            for i in range(16)
            if i not in placed
        }
        i = min(cs, key=lambda v: len(cs[v]))
        for x in cs[i]:
            yield from visit({**placed, i: x}, avail - {x})

    return list(visit({}, set(range(16))))


def direct(W, boxes):
    aut = images(W)
    family = {tuple(box[i] for i in h) for box in boxes for h in aut}
    universe = []
    masks = []
    for i, (l, h) in enumerate(W):
        pts = {l, h}
        vals = {box[i] for box in family}
        for z in vals:
            pts.update(y for y in z if l < y < h)
        pts = sorted(pts)
        universe.append((1 << (len(pts) - 1)) - 1)
        masks.append(
            {
                z: sum(1 << j for j, (u, v) in enumerate(zip(pts, pts[1:])) if z[0] <= u < v <= z[1])
                for z in vals
            }
        )
    # Outside each box means that some coordinate is in the complement.
    clauses = []
    for box in family:
        choices = [(j, universe[j] ^ masks[j][b]) for j, b in enumerate(box) if masks[j][b] != universe[j]]
        if not any(mask == universe[j] for j, mask in choices):
            clauses.append(choices)
    stats = [0, 0]

    def contradiction(dom, remaining):
        stats[0] += 1
        while True:
            leftover = []
            progress = False
            for clause in remaining:
                choices = []
                for j, mask in clause:
                    if dom[j] & mask == dom[j]:
                        break
                    if dom[j] & mask:
                        choices.append((j, mask))
                else:
                    if not choices:
                        return True
                    if len(choices) == 1:
                        j, mask = choices[0]
                        dom[j] &= mask
                        assert dom[j]
                        stats[1] += 1
                        progress = True
                    else:
                        leftover.append(choices)
            remaining = leftover
            if not progress:
                break
        if not remaining:
            return False
        # Split a wide clause first. In the central region this selects
        # an obstruction to membership of one of the two near boxes.
        for j, mask in max(remaining, key=len):
            trial = dom.copy()
            trial[j] &= mask
            assert trial[j] and trial[j] != dom[j]
            if not contradiction(trial, remaining):
                return False
        return True

    assert contradiction(universe.copy(), clauses)
    return len(aut), len(family), *stats


candidate = lines(top / "cover/candidate.txt")
other = lines(top / "try/acells.txt")
slabs = set(lines(Path("smaller/results/required-top.txt")))
assert len(candidate) == len(set(candidate)) == 96 and len(slabs) == 10
assert all((Path("reduction/outer") / (k + ".cert.json.gz")).is_file() for k in candidate)
print("graph cells automorphisms distinct_images search_nodes forced_reductions")
W = cfg(lines(top / "cover/boxes.txt")[-1])
energy = read(Path("cfg/near-r-30-d120-b120-D6-c0030.json"))
print("candidate", 97, *direct(W, [energy] + [cfg(k) for k in candidate]), flush=True)
used = set()
for j in range(1, 25):
    if j == 12:
        continue
    tag = f"g{j:03}-"
    pieces = [k for k in other if k.startswith(tag)]
    assert pieces and not used.intersection(pieces)
    for k in pieces:
        if k not in slabs:
            assert (Path("smaller/top/certs") / (k + ".cert.json.gz")).is_file()
    used.update(pieces)
    print(tag[:4], len(pieces), *direct(cfg(tag + "whole"), [cfg(k) for k in pieces]), flush=True)
assert len(used) == 60 and slabs <= used
print("PASS  direct covers of candidate and 23 alternative graphs. The g012 test uses a whole graph bound.")
