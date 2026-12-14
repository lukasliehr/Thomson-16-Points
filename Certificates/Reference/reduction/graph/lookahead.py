"""Refute a boundary state by finding a vertex that needs a new neighbor
and proving every possible way of adding one impossible. A timeout keeps it.
Use the rich+ root rule from frontier.py throughout."""

import argparse
from pathlib import Path
from multiprocessing import get_context
from frontier import Engine, E, bits, link_rank, signature, Counter


class Unknown(Exception):
    pass


class Look(Engine):
    def demand(self, n, a, c, r, depth, first=False):
        if n == 16:
            return None
        openmask = ((1 << n) - 1) ^ c
        order = sorted(bits(openmask), key=lambda j: -10 * a[j].bit_count() - (a[j] & c).bit_count())
        for w in order:
            use = []
            u = self.restrict(n, a, c | 1 << w, r)
            if u >= 0:
                hit = self.db.find(n, a, u)
                if hit:
                    use.append(hit)
                else:
                    continue
            # w cannot close. Enumerate every allowed neighborhood of a new neighbor.
            others = openmask ^ (1 << w)
            T = 0
            while True:
                self.budget -= 1
                if self.budget < 0:
                    raise Unknown
                s = T | 1 << w
                m, b, _, _, _ = E.extend_state((n, a, c, w, r), s)
                u = self.restrict(m, b, c, r)
                if u >= 0:
                    hit = self.db.find(m, b, u)
                    if hit:
                        use.append(hit)
                    elif depth == 1:
                        break
                    else:
                        hits = self.demand(m, b, u, r, depth - 1, True)
                        if hits is None:
                            break
                        use.extend(hits)
                if T == others:
                    return use
                T = (T - others) & others
            if first:
                break
        return None

    def process(self, k):
        n, a, c = E.pat_of_key(k)
        assert c
        scores = {i: link_rank(signature(a, c, i)[0], "rich+") for i in bits(c)}
        best = min(scores.values())
        # The root is closed in every such state. Its label was forgotten.
        # All choices with the least score must be covered.
        used = set()
        reach = 0
        for r in bits(c):
            if scores[r] != best:
                continue
            for depth in range(1, self.args.depth + 1):
                self.budget = self.args.limit
                try:
                    hits = self.demand(n, a, c, r, depth)
                except Unknown:
                    hits = None
                if hits is not None:
                    used.update(hits)
                    reach = max(reach, depth)
                    break
            else:
                return k, None, 0
        return k, sorted(used), reach


def init(args):
    global engine
    engine = Look(args)


def work(k):
    return engine.process(k)


def minimal(keys):
    """If the same graph with fewer closure requirements covers it, omit the cell."""
    graphs = {}
    for k in sorted(keys):
        n, a, c = E.pat_of_key(k)
        graphs.setdefault(E.gkey(n, a), []).append((c.bit_count(), k, (n, a, c)))
    for group in graphs.values():
        keep = []
        for _, k, p in sorted(group):
            if not any(E.embeds(*q, *p) for q in keep):
                keep.append(p)
                yield k


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path)
    p.add_argument("patterns", type=Path)
    p.add_argument("left", type=Path)
    p.add_argument("save", type=Path)
    p.add_argument("--depth", type=int, default=2)
    p.add_argument("--limit", type=int, default=4000)
    p.add_argument("--workers", type=int, default=1)
    args = p.parse_args()
    args.order = "rich+"
    todo = args.left.read_text().split()
    entries = dict(s.split() for s in args.patterns.read_text().splitlines() if s.strip())
    used = set()
    counts = Counter()
    left = set()
    with get_context("spawn").Pool(args.workers, initializer=init, initargs=(args,)) as pool:
        for i, (k, hits, reach) in enumerate(pool.imap(work, todo, chunksize=8), 1):
            counts[reach] += 1
            if hits is None:
                left.add(k)
            else:
                used.update(hits)
            if i % 500 == 0:
                print(i, sorted(counts.items()), len(used), flush=True)
    residue = sorted(minimal(left))
    print("input", len(todo), "refuted by depth (0 = kept)", sorted(counts.items()))
    print("used", len(used), "left", len(left), "after containment", len(residue))
    Path(str(args.save) + ".used").write_text("".join(f"{k} {entries[k]}\n" for k in sorted(used)))
    Path(str(args.save) + ".left").write_text("".join(k + "\n" for k in residue))
