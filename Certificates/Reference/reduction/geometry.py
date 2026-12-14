"""Exact four-point checks for the drawing of the 3/10 graph on the sphere."""

from fractions import Fraction as Q
import gzip, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "exact"))
import check16 as ck

if not __debug__:
    raise RuntimeError("Run without -O")
ck.use_gmpy2()


def pivots(A):
    A = [list(map(Q, row)) for row in A]
    out = []
    while A:
        p = A[0][0]
        assert p > 0
        out.append(str(p))
        A = [[x - u * v / p for x, v in zip(row[1:], A[0][1:])] for row in A[1:] for u in row[:1]]
    return ", ".join(out)


def check(cross):
    name = "cross" if cross else "inside"
    with gzip.open(HERE / "certs" / (name + ".cert.json.gz")) as f:
        ct = ck.Cert(json.load(f))
    assert ct.sizes == [1, 1, 1, 1, 12]
    t, b = Q(3, 10), Q(19, 25)
    if cross:
        w = {(0, 3): 1, (1, 2): 1, (2, 3): Q(3, 2)}
        c, L = Q(81, 32), Q(5, 8)
    else:
        w = {(0, 1): 1, (0, 2): 1, (0, 3): 1}
        c, L = Q(17, 8), Q(1, 2)
    s = 0
    for i, j in ct.edges:
        p = ct.pair[i, j]
        interval = (-1, b) if j == 4 else ((-1, t) if cross and (i, j) == (0, 1) else (t, b))
        assert tuple(ck.as_fraction(p[k]) for k in ("lo", "hi")) == interval
        e = list(map(ck.as_fraction, p["extra"])) + [Q(0)] * 2
        assert e[1] == -L * w.get((i, j), 0) and all(x == 0 for x in e[2:])
        s += e[0] * ct.npairs(i, j)
    assert s == L * c
    B = ck.as_fraction(ck.verify(ct)["bound"])
    assert B > Q("92.911655303")
    print(f"PASS  {name}  B >= {ck.dec_floor(B)}")
    for idx, weight in enumerate(w.values()):
        u = [b] * 3
        u[idx] -= (sum(w.values()) * b - c) / weight
        x, y, z = u
        if cross:
            A = [[1, -t, t, -x], [-t, 1, -y, t], [t, -y, 1, -z], [-x, t, -z, 1]]
        else:
            A = [[1, -x, -y, -z], [-x, 1, t, t], [-y, t, 1, t], [-z, t, t, 1]]
        print("  corner", *(str(a) for a in u), "   pivots", pivots(A))


if __name__ == "__main__":
    check(True)
    check(False)
