"""Enumerate the smaller side of a hypothetical vertex separator of order at most three."""

from frontier import E, bits, Path, sys, Store, HERE, Counter, itertools, time
from functools import lru_cache


def links():
    valid = [set() for _ in range(7)]
    full = [set() for _ in range(7)]
    for line in (HERE / "links.txt").read_text().splitlines():
        n, a, c = E.pat_of_key(line.split()[0])
        (x,) = bits(c)
        d = n - 1
        if d not in (4, 5, 6):
            continue
        for k in range(d + 1):
            for p in itertools.permutations(bits(a[x]), k):
                sig = tuple(sum(1 << r for r, u in enumerate(p) if a[j] >> u & 1) for j in p)
                valid[k].add(sig)
                if k == d:
                    full[k].add(sig)
    return valid, full


@lru_cache(None)
def sig(verts, rows):
    return tuple(sum(1 << r for r, u in enumerate(verts) if b >> u & 1) for b in rows)


def link(b, i):
    v = tuple(bits(b[i]))
    return sig(v, tuple(b[j] & b[i] for j in v))


def possible(n):
    k = min(3, 16 - n)
    return [(n - a, a) for a in range(1, n + 1) if n - a <= k and a <= 16 - n]


def admissible(n, b, full):
    # Every vertex with an incomplete link must be in the separator.
    forced = [i for i in range(n) if b[i].bit_count() < 4 or link(b, i) not in full[b[i].bit_count()]]
    if len(forced) > 3:
        return
    opts = [i for i in range(n) if i not in forced]
    for k, a in possible(n):
        if len(forced) > k:
            continue
        for rem in itertools.combinations(opts, k - len(forced)):
            S = sum(1 << i for i in forced) + sum(1 << i for i in rem)
            A = (1 << n) - 1 - S
            if any(not (b[i] & A) for i in bits(S)):
                continue
            yield k, A


def generate(n, prev, valid):
    # Last added vertex of minimum degree. Equal code implies isomorphism.
    out = {}
    for b in prev:
        low = min(r.bit_count() for r in b)
        for mask in range(1 << (n - 1)):
            d = mask.bit_count()
            if d > min(6, low + 1):
                continue
            a = tuple(r + (((mask >> i) & 1) << (n - 1)) for i, r in enumerate(b)) + (mask,)
            if any(not d <= r.bit_count() <= 6 for r in a):
                continue
            # At the final size a cut can contain at most three vertices of internal degree below four.
            if n == 9 and sum(r.bit_count() < 4 for r in a) > 3:
                continue
            if any(link(a, i) not in valid[a[i].bit_count()] for i in bits(mask | (1 << (n - 1)))):
                continue
            key = E.gkey(n, a)
            out[key] = a
    return list(out.values())


def main():
    valid, full = links()
    t0 = time.time()
    keys = Path(sys.argv[2]).read_text().splitlines()
    db = Store(Path(sys.argv[1]), [s.split()[0] for s in keys])
    a = [(0,)]
    total = Counter()
    left = set()
    used = set()
    for n in range(2, 10):
        a = generate(n, a, valid)
        cnt = Counter()
        for b in a:
            for k, A in admissible(n, b, full):
                cnt[k] += 1
                hit = db.find(n, b, A)
                if hit:
                    used.add(hit)
                else:
                    left.add((k, E.pkey(n, b, A)))
        total.update(cnt)
        print(n, len(a), sorted(cnt.items()), len(left), len(used), round(time.time() - t0, 1), flush=True)
    print(
        "totals",
        sorted(total.items()),
        "remaining",
        sorted(Counter(k for k, t in left).items()),
        "exclusions",
        len(used),
    )
    Path(sys.argv[3] + ".left").write_text("".join(f"{k} {t}\n" for k, t in sorted(left)))
    Path(sys.argv[3] + ".used").write_text("".join(t + "\n" for t in sorted(used)))


if __name__ == "__main__":
    main()
