"""E3, sign of a polynomial on an interval: witness generation and the reference checker of
`CAP/UniPos/PolyKernel.lean`.

Statement. Let `p(t) = sum_d P[d] t**d` with integers `P[d]`, `d = 0, ..., n`, and let `a <= b` be
dyadic numbers. Then `p >= 0` on `[a, b]` (`st = 0`), respectively `p > 0` on `[a, b]` (`st = 1`).

Witness. Cut points `a = t_0 < t_1 < ... < t_m = b`. A point is stored as a natural number `c` and
stands for `(c - off) / 2**s`.

Method. For a pair of points `c`, `c'` the variable is `t = (Mp - Mn) / L` with the linear forms
`L = 2**s (1 + y)`, `Mp = c + c' y`, `Mn = off (1 + y)`, `y >= 0`. The polynomial

    B(y) = sum_d P[d] (Mp - Mn)**d L**(n-d)

equals `L**n p(t)`. If all coefficients of `B` are nonnegative, then `p >= 0` between the two
points; if moreover its constant coefficient is positive, then `p > 0` there. Every pair of
consecutive cut points is tested, and the last pair also in the reverse order.

`check` mirrors `CAP.UniPos.checkPoly` operation by operation.
"""
from dataclasses import dataclass
from fractions import Fraction

from .packed import pack, slot
from .unipos import ge_test, mul_l2, mul_m


@dataclass(frozen=True)
class Params:
    n: int      # degree bound
    W: int      # slot width of Pp
    aH: int     # bias of Pp: 2**(aH-1)
    V: int      # slot width of the polynomials in y
    s: int      # scale of the points
    off: int    # offset of the points
    st: int     # 0: p >= 0, 1: p > 0


def mul_off(V, off, X):
    """X * (off (1 + y))"""
    return off * (X + (X << V))


def horner(P, V, Pp, c, c1):
    """The pair of `B = sum_d P[d] (Mp - Mn)**d L**(n-d)`."""
    Sp, Sn, Pw = 0, 0, 1
    bias = 1 << (P.aH - 1)
    for k in range(P.n, -1, -1):
        Sp, Sn, Pw = (mul_m(V, c, c1, Sp) + mul_off(V, P.off, Sn) + slot(P.W, Pp, k) * Pw,
                      mul_m(V, c, c1, Sn) + mul_off(V, P.off, Sp) + bias * Pw,
                      mul_l2(V, P.s, Pw))
    return Sp, Sn


def piece_ok(P, Pp, c, c1):
    B1p, B1n = horner(P, 0, Pp, c, c1)
    Bp, Bn = horner(P, P.V, Pp, c, c1)
    G = 1 << (P.V - 1)
    return (B1p < G and B1n < G and ge_test(P.V, P.n + 2, Bp, Bn)
            and slot(P.V, Bn, 0) + P.st <= slot(P.V, Bp, 0))


def check(P, Pp, c0, cuts):
    """The reference checker: `True` iff the Lean checker accepts. `cuts = [c_1, ..., c_m]`."""
    if not (1 <= P.V and P.st <= 1):
        return False
    prev, prev2 = c0, c0
    for c in cuts:
        if not (prev < c and piece_ok(P, Pp, prev, c)):
            return False
        prev, prev2 = c, prev
    return piece_ok(P, Pp, prev, prev2)


# --------------------------------------------------------------------------------------------
# Witness generation (not mirrored in Lean)
# --------------------------------------------------------------------------------------------

def make(coeffs, a, b, strict, max_depth=60):
    """Find `(Params, Pp, c0, cuts)` for the integer coefficients `coeffs` and the dyadic end points
    `a <= b` (fractions) by bisection: a piece is accepted if the test of the pair holds, otherwise it
    is halved. Raises `ValueError` if a piece of the relative width `2**-max_depth` is not accepted."""
    n = len(coeffs) - 1
    aH = max(abs(x) for x in coeffs).bit_length() + 2
    W = aH + (-aH) % 4
    Pp = pack(W, [x + (1 << (aH - 1)) for x in coeffs])
    a, b = Fraction(a), Fraction(b)
    s0 = max(a.denominator.bit_length(), b.denominator.bit_length()) - 1
    if a.denominator != 1 << (a.denominator.bit_length() - 1) or b.denominator != 1 << (b.denominator.bit_length() - 1):
        raise ValueError("the end points are not dyadic")
    VBIG = 1 << 15
    st = 1 if strict else 0

    def accepted(s, off, c, c1):
        P = Params(n=n, W=W, aH=aH, V=VBIG, s=s, off=off, st=st)
        B1p, B1n = horner(P, 0, Pp, c, c1)
        if max(B1p, B1n).bit_length() >= VBIG - 1:
            raise ValueError("increase VBIG")
        return piece_ok(P, Pp, c, c1)

    pieces = []                                   # (depth, lo, hi) with integers at the scale 2**(s0 + depth)
    lo0, hi0 = int(a * 2 ** s0), int(b * 2 ** s0)
    off0 = max(0, -lo0)
    stack = [(0, lo0, hi0)]
    while stack:
        depth, lo, hi = stack.pop()
        off = off0 << depth
        if lo == hi or accepted(s0 + depth, off, lo + off, hi + off):
            pieces.append((depth, lo, hi))
            continue
        if depth >= max_depth:
            raise ValueError(f"no certificate near t = {float(Fraction(lo, 2 ** (s0 + depth)))}")
        mid = lo + hi
        stack.append((depth + 1, mid, 2 * hi))
        stack.append((depth + 1, 2 * lo, mid))
    dmax = max(d for d, _, _ in pieces)
    s, off = s0 + dmax, off0 << dmax
    scaled = sorted((lo << (dmax - d), hi << (dmax - d)) for d, lo, hi in pieces)
    c0 = scaled[0][0] + off
    cuts = [hi + off for lo, hi in scaled if hi > lo]
    pts = [c0] + cuts
    if any(x >= y for x, y in zip(pts, pts[1:])) or (cuts and cuts[-1] != (hi0 << dmax) + off):
        raise AssertionError("the pieces do not form a partition")
    bits = 0
    pairs = list(zip(pts, pts[1:])) + [(pts[-1], pts[-2] if len(pts) > 1 else pts[-1])]
    for c, c1 in pairs:
        B1p, B1n = horner(Params(n=n, W=W, aH=aH, V=0, s=s, off=off, st=st), 0, Pp, c, c1)
        bits = max(bits, B1p.bit_length(), B1n.bit_length())
    P = Params(n=n, W=W, aH=aH, V=bits + 1, s=s, off=off, st=st)
    return P, Pp, c0, cuts
