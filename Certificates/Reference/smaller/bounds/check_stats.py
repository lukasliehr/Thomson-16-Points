"""Verify graph-count inequalities for the N=16 Thomson problem in exact arithmetic.

Each factor acts on the direct sum of Chebyshev bases for the two contact
intervals.  The marked point is omitted from its own endpoint sum.
"""

from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(BASE / "reduction" / "degree"))
from check import X, Y, Z, one, Q, box, f, leg, cheb, gram, test_box, TARGET


class Counts:
    def __init__(self, path):
        data = json.loads(Path(path).read_text())
        d = 2 ** data["scale"]
        self.F = [gram(R, len(R), d) for R in data["roots"]]
        self.neg = data["noncontact"]
        assert len(self.neg) == len(self.F)
        for k, (A, n) in enumerate(zip(self.F, self.neg)):
            assert 0 < n < len(A) and k + max(n, len(A) - n) - 1 <= 12
        self.Z = [Q(z * z, d * d) for z in data["zonal"]]
        self.c = Q(data["constant"], d)
        self.linear = [Q(z, d) for z in data["linear"]]
        assert len(self.linear) == 4 and len(self.Z) <= 24

    def kernel(self, u, v, w):
        t, a, H = u
        s, b, K = v
        A = w - t * s
        B = (1 - t * t) * (1 - s * s)
        R = [one, A]
        val = 0
        for k, F in enumerate(self.F):
            if k >= 2:
                R.append(2 * A * R[-1] - B * R[-2])
            p = self.neg[k]
            U = range(p, len(F)) if a else range(p)
            V = range(p, len(F)) if b else range(p)
            val += R[k] * sum(
                H[i] * sum(F[r][q] * K[j] for j, q in enumerate(V))
                for i, r in enumerate(U)
            )
        return val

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
        for i, x in enumerate((X, Y, Z)):
            edge = i >= 3 - j
            lo, hi = box((0, 1) if edge else (0, 2))
            t = lo + (hi - lo) * x
            u = (t, edge, cheb(2 * x - 1, 12))
            slots.append(u)
            A = f(t) - 2 * self.kernel(u, u, one)
            A -= 2 * sum(z * p for z, p in zip(self.Z, leg(t, len(self.Z))[1:]))
            P += A * Q(1, 14)
        for i in range(3):
            P -= 2 * self.kernel(slots[i], slots[(i + 1) % 3], slots[(i + 2) % 3][0])
        u, v, w = [x[0] for x in slots]
        return P, 1 + 2 * u * v * w - u * u - v * v - w * w

    def verify(self, executable):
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
        a, b, c, d = self.linear
        if B <= TARGET:
            raise RuntimeError("Insufficient bound")
        if a > 0 and b == 0 and c == 0 and d == -35 * a:
            label = "m >= 36"
        elif a > 0 and a == -2 * b and c == 0 and d == 54 * b:
            label = "T - 2m + 56 <= 1"
        elif a > 0 and b == 0 and a == -10 * c and d == 230 * c:
            label = "n4 <= 9"
        elif b < 0 and c == 0 and a + 2 * b > 0 and d == -36 * (a + 2 * b) + 55 * b:
            label = "if H == 1 then m >= 37"
        elif b < 0 and c == 0 and a + 2 * b < 0 and d == -44 * (a + 2 * b) + 55 * b:
            label = "if H == 1 then m <= 43"
        elif b < 0 and c < 0 and a + 2 * b + 10 * c == 0 and d == 231 * c + 55 * b:
            label = "if H == 1 then n4 <= 8"
        else:
            raise ValueError("Unrecognised graph statistic")
        print("PASS", label, "margin (units of 1e-9)", int((B - TARGET) * 10**9))
        return B


if __name__ == "__main__":
    for path in sys.argv[2:]:
        print("Checking", Path(path).name, flush=True)
        Counts(path).verify(Path(sys.argv[1]).resolve())
