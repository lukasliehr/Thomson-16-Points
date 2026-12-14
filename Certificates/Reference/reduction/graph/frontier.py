"""Finite conditional reduction to a frontier of patterns. Read PROOF.md first.

The graph argument uses only containment of cells and explicitly checked embeddings.
Each key on the witness list needs its SDP proof. There is no assumption that the
surviving patterns are realizable, or that a solver correctly identifies survivors.
"""

import argparse, ctypes, itertools, sys, time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE.parent / "src"))
import enum16 as E
from enum16 import bits

vec = ctypes.c_int * 16


class Store:
    def __init__(self, path, entries):
        self.lib = ctypes.CDLL(str(path.resolve()))
        self.lib.insert.restype = None
        self.lib.ready.restype = None
        self.ps = [None]
        for key in entries:
            n, a, c = E.pat_of_key(key)
            assert 0 < n <= 16
            self.lib.insert(n, c, vec(*a), len(self.ps))
            self.ps.append((key, n, a, c))
        self.lib.ready()
        self.image = vec()

    def find(self, n, a, c):
        i = self.lib.match(n, c, vec(*a), self.image)
        if not i:
            return None
        key, m, b, d = self.ps[i]
        h = self.image[:m]
        # Check the injection, all edges and nonedges and every required closure.
        assert len(set(h)) == m and 0 <= min(h) <= max(h) < n
        universe = sum(1 << j for j in h)
        for j, k in enumerate(h):
            assert a[k] & universe == sum(1 << h[u] for u in bits(b[j]))
            if d >> j & 1:
                assert c >> k & 1 and not (a[k] & ~universe)
        return key


def link_rank(rows, order):
    d = len(rows)
    e = sum(x.bit_count() for x in rows) // 2
    if order.startswith("rich"):
        return 100 * d - 10 * e + sum(x.bit_count() ** 2 for x in rows) // 2
    if order.startswith("dense"):
        return 20 * d - e
    if order == "sparse":
        return 20 * d + e
    return 20 * d


def link_table(order):
    """For every ordered induced link and subset of its already closed neighbors,
    list all possible ranks and degrees of completions."""
    table = {}
    for line in (HERE / "links.txt").read_text().splitlines():
        n, a, c = E.pat_of_key(line.split()[0])
        (x,) = bits(c)
        d = n - 1
        if d not in (4, 5, 6):
            continue
        assert a[x] == ((1 << n) - 1) ^ (1 << x)
        rank = link_rank([a[i] ^ (1 << x) for i in bits(a[x])], order)
        for k in range(d + 1):
            for p in itertools.permutations(bits(a[x]), k):
                rest = a[x] ^ sum(1 << j for j in p)
                rows = tuple(sum(1 << r for r, u in enumerate(p) if a[j] >> u & 1) for j in p)
                can_close = sum(1 << i for i, j in enumerate(p) if not a[j] & rest)
                b = can_close
                while True:
                    table.setdefault((rows, b), set()).add((rank, d))
                    if b == 0:
                        break
                    b = (b - 1) & can_close
    return {k: sorted(v) for k, v in table.items()}


def signature(a, c, i):
    p = list(bits(a[i]))
    return (
        tuple(sum(1 << r for r, u in enumerate(p) if a[j] >> u & 1) for j in p),
        sum(1 << j for j, u in enumerate(p) if c >> u & 1),
    )


class Engine:
    def __init__(self, args):
        self.args = args
        self.entries = {
            s.split()[0]: int(s.split()[1]) for s in args.patterns.read_text().splitlines() if s.strip()
        }
        self.db = Store(args.library, self.entries)
        self.table = link_table(args.order) if args.order != "plain" else None
        self.used = Counter()
        self.out = set()
        self.stats = Counter()
        self.start = time.time()

    def restrict(self, n, a, c, root):
        if n == 16:
            c = (1 << 16) - 1
        if self.table is None:
            if c >> root & 1 and any(a[i].bit_count() < a[root].bit_count() for i in bits(c)):
                return -1
            return c
        # Every completion has a link in the table. Iterate forced closures.
        if any(row.bit_count() > 6 for row in a):
            return -1
        while True:
            new = c
            r = link_rank(signature(a, c, root)[0], self.args.order) if c >> root & 1 else 0
            extra = 0
            bounds = {}
            for i in sorted(range(n), key=lambda j: -a[j].bit_count()):
                d = a[i].bit_count()
                hi = d if c >> i & 1 else d + 16 - n
                mx = -1
                mn = 8
                for score, deg in self.table.get(signature(a, c, i), ()):
                    if score >= r and deg <= hi:
                        mx = max(mx, deg)
                        mn = min(mn, deg)
                if mx < d:
                    return -1
                if mx == d:
                    new |= 1 << i
                extra += mx - d
                bounds[i] = (mn, mx)
            # At most extra new edges to this patch. The outside has degree budget 6s.
            s = 16 - n
            if (sum(x.bit_count() for x in a) + min(2 * extra + s * (s - 1), extra + 6 * s)) < 70:
                return -1
            if new == c:
                if c >> root & 1 and self.args.order.endswith(("+", "-")):
                    side = 1 if self.args.order[-1] == "+" else -1
                    for i in bits(c ^ (1 << root)):
                        if link_rank(signature(a, c, i)[0], self.args.order) != r:
                            continue
                        if (
                            side
                            * (
                                sum(bounds[j][side == 1] for j in bits(a[root] & ~a[i]))
                                - sum(bounds[j][side != 1] for j in bits(a[i] & ~a[root]))
                            )
                            < 0
                        ):
                            return -1
                return c
            c = new

    def step(self, st, nextstates):
        n, a, c, v, root = st
        k = n
        ce = self.restrict(n, a, c, root)
        if ce < 0:
            self.stats[k, "rule"] += 1
            return
        hit = self.db.find(n, a, ce)
        if hit:
            self.stats[k, "excluded"] += 1
            self.used[hit] += 1
            return
        if n == self.args.stop:
            self.stats[k, "boundary"] += 1
            self.out.add(E.pkey(n, a, ce))
            return
        key, rep, order = E.canon_state(st, True)
        if key in nextstates:
            return
        nextstates[key] = (rep, E.mapmask(ce, order))
        self.stats[k, "kept"] += 1

    def run(self):
        curr = {}
        self.step(E.START, curr)
        for k in range(1, self.args.stop):
            nxt = {}
            todo = list(curr)
            done = set()
            while todo:
                key = todo.pop()
                if key in done:
                    continue
                done.add(key)
                st, ce = curr[key]
                n, a, c, v, root = st
                assert n == k
                if v >= 0:
                    child = E.close_state(st)
                    before = len(curr)
                    self.step(child, curr)
                    if len(curr) > before:
                        todo.append(next(reversed(curr)))
                    if ce >> v & 1:
                        continue
                # A closed vertex in ce cannot meet any as yet unseen point.
                for s in E.ext_sets((n, a, ce, v, root)):
                    self.step(E.extend_state(st, s), nxt)
            print(
                k,
                "states",
                len(done),
                "used",
                len(self.used),
                "so far",
                "frontier",
                len(self.out),
                f"{time.time() - self.start:.1f} s",
                flush=True,
            )
            curr = nxt
        for k in range(1, self.args.stop + 1):
            print(k, dict((t, self.stats[k, t]) for t in ("rule", "excluded", "kept", "boundary")))
        print(
            "unique exclusions",
            len(self.used),
            "by size",
            sorted(Counter(int(k.split(".")[0]) for k in self.used).items()),
        )
        print("remaining distinct patterns", len(self.out))
        if self.args.save:
            pre = str(self.args.save)
            Path(pre + ".used").write_text("".join(f"{k} {self.entries[k]}\n" for k in sorted(self.used)))
            Path(pre + ".left").write_text("".join(k + "\n" for k in sorted(self.out)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path)
    p.add_argument("patterns", type=Path)
    p.add_argument(
        "--order",
        choices=["plain", "min", "dense", "dense+", "dense-", "rich+", "rich-", "rich", "sparse"],
        default="dense",
    )
    p.add_argument("--stop", type=int, choices=range(2, 17), default=11)
    p.add_argument("--save", type=Path)
    Engine(p.parse_args()).run()
