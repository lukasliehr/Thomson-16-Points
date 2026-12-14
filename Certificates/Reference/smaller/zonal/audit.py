"""Cross-check every coefficient by polarization and spot-check the integer
kernel using Python big integers. This is separate from the proof pipeline."""

from fractions import Fraction as Q
import struct
import tempfile
from math import comb
from certify import Proof, kernel, chord, load, here, intervals


def check_table(proof):
    n = 2 * proof.d + 1
    steps = 1 << proof.depth
    pointer = 0
    for lo, hi in proof.bounds:
        a = chord(hi)
        b = chord(lo) + 1
        scale = steps * 10**9
        for j in range(steps):
            A = a * steps + (b - a) * j
            B = A + b - a
            for i in range(n + 1):
                # Blossom of r^k with n-i arguments A, i arguments B.
                moment = [
                    Q(
                        sum(comb(n - i, k - h) * comb(i, h) * A ** (k - h) * B**h for h in range(k + 1)),
                        comb(n, k) * scale**k,
                    )
                    for k in range(n + 1)
                ]
                sequence = [Q(1)]
                for l in range(1, proof.d + 1):
                    # P_l(1-r^2/2) in powers of r^2 from Rodrigues' formula
                    sequence.append(
                        -2
                        * sum(
                            (-1) ** m * comb(l, m) * comb(l + m, m) * moment[2 * m + 1] / 4**m
                            for m in range(l + 1)
                        )
                    )
                for c in sequence:
                    assert (c * (1 << 26)) // moment[1] == proof.coeffs[pointer]
                    pointer += 1
    assert pointer == len(proof.coeffs)
    print("Independent coefficients matched", pointer, "at depth", proof.depth)


def independent(proof, slots, ranks, buf, cuts):
    mats = []
    p = 0
    for rank in ranks:
        rows = [struct.unpack_from("<16h", buf, p + 32 * j) for j in range(rank)]
        p += 32 * rank
        mats.append([[sum(r[i] * r[j] for r in rows) for i in range(16)] for j in range(16)])
    s = -sum(m[i][i] for m in mats for i in range(16)) * (1 << 26)
    c = proof.coeffs
    for p, (i, j) in enumerate((i, j) for i in range(16) for j in range(i + 1, 16)):
        z = [1 << 30] + [m[i][j] for m in mats]
        start, end = cuts[2 * p : 2 * p + 2]
        stride = len(z) * 2
        R = slots[p] * proof.count
        s += min(
            sum(v * (c[r * len(z) + k] + int(v < 0)) for k, v in enumerate(z))
            for r in range(R + start * stride, R + end * stride)
        )
    return Q(s // (1 << 14), 1 << 42)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        fn = kernel(tmp)
        for depth in (4, 5):
            p = Proof(fn, 5, depth, slabs=True)
            check_table(p)
            for num, (k, d, _, ranks, buf) in enumerate(load(here / "fast.gz")):
                if num == 4:
                    break
                slots = bytes(p.ids[t] for _, t in intervals(k))
                cuts = bytes([0, 1 << depth]) * 120 if num % 2 == 0 else bytes([5, 12]) * 120
                assert independent(p, slots, ranks, buf, cuts) == p.evaluate(slots, ranks, buf, cuts)
            print("PASS  reference arithmetic for full and restricted intervals")


if __name__ == "__main__":
    main()
