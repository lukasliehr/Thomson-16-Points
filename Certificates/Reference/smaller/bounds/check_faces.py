"""Stationary bounds on face and vertex statistics. Requires no crossings,
4 <= degree <= 6, and every distinct product <= 717/1000.
"""

from pathlib import Path
import sys
import json
from check_cross import eval_cheb, positive, sqrt_outer
from check_stats import Counts, X, Y, Z, one, Q, leg, cheb, gram, test_box, TARGET

BOX = [(Q(-1), Q(3, 10)), (Q(3, 10), Q(717, 1000))]


class Face(Counts):
    def __init__(self, path):
        super().__init__(path)
        data = json.loads(Path(path).read_text())
        d = 2 ** data["scale"]

        def frac(v):
            return Q(v, d)

        self.st = [list(map(frac, v)) for v in data["st"]]
        assert len(self.st) == 2 and max(map(len, self.st)) <= 24
        self.factors = {}
        for name, M in data["factors"].items():
            assert (
                name in ["0min", "1min", "0max", "1max", "1common"] and 0 < len(M) <= 13
            )
            self.factors[name] = gram(M, len(M), d)
        self.U = []
        for i, (lo, hi) in enumerate(BOX):
            rec = data["approx"][i]
            h = list(map(frac, rec["h"]))
            q = list(map(frac, rec["q"]))
            ep = frac(rec["ep"])
            er = frac(rec["er"])
            assert ep >= 0 and er >= 0 and len(h) <= 25 and len(q) <= 24
            self.U.append((h, q, ep, er))
            left = sqrt_outer(2 - 2 * hi, False)
            right = sqrt_outer(2 - 2 * lo, True)
            w = 1 - X**2 * Q(1, 2)
            z = (2 * w - hi - lo) * Q(1) / (hi - lo)
            R = 1 + (1 + w) * eval_cheb(z, self.st[i])
            H = eval_cheb(z, h)
            G = eval_cheb(z, q)
            n = positive(R - X * (H - ep), left, right)
            n += positive(1 - X**3 * (G - er), left, right)
            n += positive(X**3 * (G + er) - 1, left, right)
            print("radial checks", i, n, flush=True)

    def polynomial(self, j):
        a, b, c, d = self.linear
        P = (
            -self.c
            + a * Q(j, 14)
            + b * int(j == 3)
            + c * (j * (j - 1) // 2)
            + d * Q(1, 560)
        )
        slots = []
        coords = []
        for i, x in enumerate((X, Y, Z)):
            edge = int(i >= 3 - j)
            lo, hi = BOX[edge]
            t = lo + (hi - lo) * x
            y = 2 * x - 1
            coords.append(y)
            u = (t, edge, cheb(y, 12))
            slots.append(u)
            h, q, ep, er = self.U[edge]
            A = eval_cheb(y, h) - ep - 2 * self.kernel(u, u, one)
            A -= 2 * sum(z * p for z, p in zip(self.Z, leg(t, len(self.Z))[1:]))
            P += A * Q(1, 14)
            others = j - edge
            weights = {
                "min": Q(2 * (edge - 4), 14) + others,
                "max": Q(2 * (6 - edge), 14) - others,
                "common": Q(2, 14) - int(others == 2),
            }
            for name, mult in weights.items():
                F = self.factors.get(str(edge) + name)
                if F is None:
                    continue
                V = u[2][: len(F)]
                P -= mult * sum(
                    v * sum(w * c for w, c in zip(V, row)) for v, row in zip(V, F)
                )
        for i in range(3):
            h = (i + 1) % 3
            w = slots[(i + 2) % 3][0]
            P -= 2 * self.kernel(slots[i], slots[h], w)
            for x, y in ((i, h), (h, i)):
                st = self.st[slots[x][1]]
                _, q, _, er = self.U[slots[y][1]]
                P += (
                    (w - slots[i][0] * slots[h][0])
                    * eval_cheb(coords[x], st)
                    * eval_cheb(coords[y], q)
                )
                P -= sum(map(abs, st)) * er
        u, v, w = [x[0] for x in slots]
        return P, 1 + 2 * u * v * w - u * u - v * v - w * w

    def checked(self, executable):
        B = 560 * self.c - 16 * sum(self.Z)
        loss = Q(0)
        for j in range(4):
            v, n = test_box([j], *self.polynomial(j), executable)
            print("  subdivisions", n, "per-triple loss", v, flush=True)
            loss = max(loss, v)
        B -= 560 * loss
        print(
            "verified lower bound",
            float(B),
            "linear coefficients",
            self.linear,
            flush=True,
        )
        return B, self.linear


# m ranges 36 to 42 with no pentagon and 37 to 40 with one.
LIMITS = {
    0: {36: 9, 37: 8, 38: 7, 39: 7, 40: 6, 41: 5, 42: 4},
    1: {37: 6, 38: 6, 39: 5, 40: 4},
}


def certify(paths, executable):
    cuts = []
    for path in paths:
        print("Checking", Path(path).name, flush=True)
        cuts.append(Face(path).checked(executable))
    for H, limits in LIMITS.items():
        for m, upper in limits.items():
            for n4 in range(upper + 1, 10):
                # Degrees are in {4,5,6}. W = n4 + 10m - 240.
                T = 2 * m - 56 + H
                W = n4 + 10 * m - 240
                B = max(B - a * m - b * T - c * W - d for B, (a, b, c, d) in cuts)
                if B <= TARGET:
                    raise ValueError(f"No exclusion for m={m}, H={H}, n4={n4}")
            print(f"PASS H={H}, m={m} => n4 <= {upper}")


if __name__ == "__main__":
    certify(sys.argv[2:], Path(sys.argv[1]).resolve())
