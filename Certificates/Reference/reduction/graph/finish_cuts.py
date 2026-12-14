"""Close residual separator cases by exact graph extension. No SDP is solved here."""

import sys
from pathlib import Path
from frontier import E, Store, bits, link_table, signature

if not __debug__:
    raise RuntimeError("Run without -O")


class Completion:
    def __init__(self, db):
        self.table = link_table("min")
        self.db = db
        self.used = set()
        self.visits = 0

    def prove(self, a, c, required, sep, prev=0, base=0, w=-1):
        self.visits += 1
        n = len(a)
        if n == 16:
            c = (1 << 16) - 1
        while True:
            new = c
            for i in sorted(range(n), key=lambda j: -a[j].bit_count()):
                d = a[i].bit_count()
                if d > 6:
                    return
                poss = self.table.get(signature(a, c, i), ())
                if c >> i & 1:
                    if (20 * d, d) not in poss:
                        return
                elif not poss:
                    return
                elif max(deg for s, deg in poss) == d:
                    new |= 1 << i
            if new & required:
                return
            if new == c:
                break
            c = new
        hit = self.db.find(n, a, c)
        if hit:
            self.used.add(hit)
            return
        if n == 16:
            raise ValueError("unexcluded full graph " + E.pkey(n, a, c))
        op = ((1 << n) - 1) ^ c
        # The smaller sides of disconnected graphs must already be excluded.
        if not op:
            return
        if w < 0 or c >> w & 1:
            w = max(bits(op), key=lambda j: (a[j].bit_count() + 3 * ((sep >> j) & 1), (a[j] & c).bit_count()))
            base = n
            prev = 1 << n
        if not (required >> w & 1) and a[w].bit_count() >= 4:
            self.prove(a, c | 1 << w, required, sep)
        # Within this one fan, sort future neighbors by their adjacency masks
        # restricted to the labels present at the start of the fan.
        for s in E.ext_sets((n, a, c, w, w)):
            proj = s & ((1 << base) - 1)
            if proj > prev:
                continue
            _, b, _, _, _ = E.extend_state((n, a, c, w, w), s)
            self.prove(b, c, required & ~s, sep, proj, base, w)


if __name__ == "__main__":
    so, initial, patterns, out = map(Path, sys.argv[1:])
    db = Store(so, [s.split()[0] for s in patterns.read_text().splitlines()])
    problem = Completion(db)
    cases = initial.read_text().splitlines()
    for line in cases:
        k, t = line.split()
        assert 1 <= int(k) <= 3
        n, a, c = E.pat_of_key(t)
        sep = ((1 << n) - 1) ^ c
        assert sep.bit_count() == int(k)
        before = problem.visits
        problem.prove(a, c, sep, sep)
        print(k, t, problem.visits - before, flush=True)
    out.write_text("".join(k + "\n" for k in sorted(problem.used)))
    print("PASS  residual separators", len(cases), "calls", problem.visits, "exclusions", len(problem.used))
