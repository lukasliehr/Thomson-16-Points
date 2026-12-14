"""Cross-check extreme degrees using only circular order and the actual
small forbidden patterns. No use of the project's link generation or matching.
"""

from pathlib import Path
from itertools import combinations
from collections import Counter


def check(condition):
    if not condition:
        raise ValueError("failed assertion")


def decode(k):
    n, b, z = k.split(".")
    n = int(n)
    check(n == len(b) and int(z, 16) < (1 << (n * n)))
    rows = [(int(z, 16) >> (n * (n - 1 - i))) & ((1 << n) - 1) for i in range(n)]
    check(all((r >> i) & 1 == 0 for i, r in enumerate(rows)))
    check(all((rows[i] >> j) & 1 == (rows[j] >> i) & 1 for i, j in combinations(range(n), 2)))
    return rows, b


def find(h, closed, p, flags):
    m = len(p)
    if m > len(h):
        return
    order = sorted(range(m), key=lambda j: (flags[j], p[j].bit_count()), reverse=True)
    F = [-1] * m

    def dfs(i, used):
        if i == m:
            return F.copy()
        j = order[i]
        for x in range(len(h)):
            if x in used or p[j].bit_count() > h[x].bit_count():
                continue
            if flags[j] == "1" and (x not in closed or p[j].bit_count() != h[x].bit_count()):
                continue
            if any(((p[j] >> t) & 1) != ((h[x] >> F[t]) & 1) for t in order[:i]):
                continue
            F[j] = x
            answer = dfs(i + 1, used | {x})
            if answer is not None:
                return answer

    return dfs(0, set())


def case(d, flags):
    h = [(1 << (d + 1)) - 2] + [1] * d
    closed = set() if d == 8 else {0}
    if d > 1:
        for i in range(d):
            if (flags >> i) & 1:
                j = i + 1
                k = (j % d) + 1
                h[j] |= 1 << k
                h[k] |= 1 << j
    for name, (p, b) in patterns:
        if not closed and "1" in b:
            continue
        image = find(h, closed, p, b)
        if image is None:
            continue
        check(len(set(image)) == len(p) == len(image))
        for i, x in enumerate(image):
            selected = {image[j] for j in range(len(p)) if (p[i] >> j) & 1}
            dest = {y for y in range(len(h)) if (h[x] >> y) & 1}
            check(dest.intersection(image) == selected)
            if b[i] == "1":
                check(x in closed and selected == dest)
        return name
    raise AssertionError((d, flags))


patterns = [
    (s.split()[0], decode(s.split()[0]))
    for s in Path("reduction/link-witnesses.txt").read_text().splitlines()
]
check(len(patterns) == 42)
for d, pieces in [(0, 1), (1, 1), (2, 2), (8, 256)]:
    picked = Counter(case(d, i) for i in range(pieces))
    print("PASS  degree", d, "tests", sum(picked.values()), "unique witnesses", len(picked))
