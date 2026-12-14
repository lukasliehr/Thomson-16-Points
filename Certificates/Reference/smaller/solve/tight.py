"""Implications of the common-neighbor and stationary separation theorems."""

from fractions import Fraction as Q
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src"))
from enum16 import pat_of_key


def intervals(key):
    n, a, c = pat_of_key(key)
    b = Q(717, 1000)
    t = Q(3, 10)
    if n == 16:
        c = 65535
    for i in range(n):
        for j in range(i + 1, n):
            edge = a[i] >> j & 1
            L, H = (t, b) if edge else (Q(-1), t)
            m = (a[i] & a[j]).bit_count()
            if m:
                L = max(L, 2 * m * t * t / (1 + (m - 1) * b) - 1)
            elif (c >> i & 1) or (c >> j & 1):
                if edge:
                    L = Q(1, 2)
                else:
                    H = -Q(3, 20)
            yield (i, j), (L, H)
    if n < 16:
        for i in range(n):
            closed = c >> i & 1
            nodual = closed and (a[i] & ~c) == 0
            yield (i, n), (Q(-1), -Q(3, 20) if nodual else (t if closed else b))
        if n < 15:
            yield (n, n), (Q(-1), b)
