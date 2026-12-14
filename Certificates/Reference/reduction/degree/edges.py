"""One-class witness for at least 35 contacts. Use the same Bernstein verifier."""

from check import *


class EdgeCheck(Check):
    def __init__(self, data):
        n = 2 ** data["scale"]
        group = data["group"]
        self.F = [[gram(B, len(group) - j, n) for j, B in enumerate(group)]]
        self.Z = [Q(z * z, n * n) for z in data["Z"]]
        self.c = Q(data["c"], n)

    def constant(self):
        return 560 * self.c - 16 * (sum(sum(r) for r in self.F[0][0]) + sum(self.Z))

    def polynomial(self, j):
        P = -self.c - Q(34 * 11, 560000) + Q(11 * j, 14000)
        t = []
        for i, x in enumerate((X, Y, Z)):
            lo, hi = box((0, 1) if i >= 3 - j else (0, 2))
            w = lo + (hi - lo) * x
            t.append(w)
            A = f(w) - 2 * sum(z * p for z, p in zip(self.Z, leg(w, len(self.Z))[1:]))
            A -= 2 * (2 * self.S(0, one, w, w) + self.S(0, w, w, one))
            P += A * Q(1, 14)
        u, v, w = t
        P -= 2 * (self.S(0, u, v, w) + self.S(0, u, w, v) + self.S(0, v, w, u))
        det = 1 + 2 * u * v * w - u * u - v * v - w * w
        return P, det


if __name__ == "__main__":
    chk = EdgeCheck(json.loads(Path(sys.argv[1]).read_text()))
    print("raw bound", float(chk.constant()))
    loss = Q(0)
    for j in range(4):
        v, n = test_box([j], *chk.polynomial(j), Path(sys.argv[2]).resolve())
        print("nodes", n, "possible loss per 560", float(v * 560), flush=True)
        loss = max(loss, v)
    B = chk.constant() - 560 * loss
    print("verified bound", float(B))
    if B <= TARGET:
        raise ValueError("not sufficient")
    print("PASS  at least 35 contacts, excess in units of 1e-9 >=", int((B - TARGET) * 10**9))
