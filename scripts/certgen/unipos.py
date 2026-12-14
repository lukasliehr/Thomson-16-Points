"""E3, the minorant condition: witness generation and the reference checker.

Statement. Let `Hh[d]`, `d = 0, ..., 2D`, be integers and `Dn` a natural number, and put
`Hhat(t) = sum_d Hh[d] t**d`. Then

    Hhat(t) <= Dn * (2 - 2t)**(-1/2)     for all  -1 <= t < 1.

This is `H <= f` for the Coulomb potential `f(t) = (2 - 2t)**(-1/2)` and `H = Hhat / Dn`. It
follows from `Dn**2 - (2 - 2t) Hhat(t)**2 >= 0`, which the checker verifies.

Witness. Cut points `1 = t_m > ... > t_0 = -1` of the form `t_k = 1 - lam_k / 2**s` with natural
numbers `2**(s+1) = lam_0 > lam_1 > ... > lam_m = 0`.

Method. On the piece between `lam_k` and `lam_(k+1)` the variable is `t = (L2 - M) / L2` with the
linear forms `L2 = 2**s (1 + y)` and `M = lam_k + lam_(k+1) y`, `y >= 0`. The polynomial

    B(y) = Dn**2 L2**(4D+1) - 2 M Hb(y)**2,     Hb = sum_d Hh[d] (L2 - M)**d L2**(2D-d),

equals `L2**(4D+1) (Dn**2 - (2 - 2t) Hhat(t)**2)`. If all coefficients of `B` are nonnegative, then
`B(y) >= 0` for `y >= 0`, hence the inequality holds on the piece. The coefficients of `B` are, up
to positive factors, the Bernstein coefficients of the polynomial on the piece.

Arithmetic. A polynomial in `y` with natural coefficients is the number obtained at `y = 2**V`;
a polynomial with integer coefficients is a pair (positive part, negative part). `Hb` is computed
by Horner's rule with the two linear forms, which are shifts and products with small numbers.
The same program with `V = 0` gives the sums of the coefficients, which bound the coefficients.

Data layout. `Hp` is the packed number of the identity (`threepoint.py`): slot `d` of width `W`
is `Hh[d] + 2**(aH-1)`.

`check` mirrors `CAP.UniPos.check` of `CAP/UniPos/Kernel.lean` operation by operation.
"""
from dataclasses import dataclass
from functools import lru_cache
from gmpy2 import mpz

from .packed import monus, ones, slot


@dataclass(frozen=True)
class Params:
    D: int     # the polynomial has degree at most 2 D
    W: int     # slot width of Hp
    aH: int    # bias of Hp: 2**(aH-1)
    V: int     # slot width of the polynomials in y
    s: int     # the cut points are 1 - lam / 2**s


def mul_l2(V, s, X):
    """X * (2**s (1 + y))"""
    return (X + (X << V)) << s


def mul_m(V, lk, lk1, X):
    """X * (lk + lk1 y)"""
    return lk * X + lk1 * (X << V)


def horner(P, V, Hp, lk, lk1):
    """The pair of `Hb = sum_d Hh[d] (L2 - M)**d L2**(2D-d)`."""
    Sp, Sn, Pw = mpz(0),mpz(0),mpz(1)
    bias = 1 << (P.aH - 1)
    for k in range(2 * P.D, -1, -1):
        Sp, Sn, Pw = (mul_l2(V, P.s, Sp) + mul_m(V, lk, lk1, Sn) + slot(P.W, Hp, k) * Pw,
                      mul_l2(V, P.s, Sn) + mul_m(V, lk, lk1, Sp) + bias * Pw,
                      mul_l2(V, P.s, Pw))
    return Sp, Sn


@lru_cache(maxsize=128)
def pow_l2(V, s, cnt):
    x = 1
    for _ in range(cnt):
        x = mul_l2(V, s, x)
    return x


def bern(P, V, Hp, Dn, lk, lk1):
    """The pair of `B = Dn**2 L2**(4D+1) - 2 M Hb**2`."""
    Sp, Sn = horner(P, V, Hp, lk, lk1)
    Ep = Sp * Sp + Sn * Sn
    En = 2 * (Sp * Sn)
    return (Dn * Dn * pow_l2(V, P.s, 4 * P.D + 1) + 2 * mul_m(V, lk, lk1, En),
            2 * mul_m(V, lk, lk1, Ep))


def ge_test(V, m, Bp, Bn):
    """Every slot of `Bn` is at most the corresponding slot of `Bp` (m slots below 2**(V-1))."""
    Dd = monus(Bp, Bn)
    return Dd + Bn == Bp and Dd & (((1 << V) - (1 << (V - 1))) * ones(V, m)) == 0


def interval_ok(P, Hp, Dn, lk, lk1):
    Bp, Bn = bern(P, P.V, Hp, Dn, lk, lk1)
    B1p, B1n = bern(P, 0, Hp, Dn, lk, lk1)          # sums of the coefficients
    G = 1 << (P.V - 1)
    return B1p < G and B1n < G and ge_test(P.V, 4 * P.D + 4, Bp, Bn)


def check(P, Hp, Dn, cuts):
    """The reference checker: `True` iff the Lean checker accepts. `cuts = [lam_1, ..., lam_m]`."""
    if not 1 <= P.V:
        return False
    prev = 1 << (P.s + 1)
    for lam in cuts:
        if not (lam < prev and interval_ok(P, Hp, Dn, prev, lam)):
            return False
        prev = lam
    return prev == 0


# --------------------------------------------------------------------------------------------
# Witness generation (not mirrored in Lean)
# --------------------------------------------------------------------------------------------

def make_cuts(D, W, aH, Hp, Dn, max_depth=40):
    """Find `(Params, cuts)` by bisection of `[-1, 1]`: a piece is accepted if all coefficients of
    `B` are nonnegative, otherwise it is halved. Raises `ValueError` if a piece of width
    `2**(1 - max_depth)` is not accepted."""
    VBIG = 1 << 14

    def accepted(depth, lk, lk1):
        """the piece between lk and lk1 at the scale s = depth"""
        P = Params(D=D, W=W, aH=aH, V=VBIG, s=depth)
        Bp, Bn = bern(P, VBIG, Hp, Dn, lk, lk1)
        B1p, B1n = bern(P, 0, Hp, Dn, lk, lk1)
        if max(B1p, B1n).bit_length() >= VBIG - 1:
            raise ValueError("increase VBIG")
        return ge_test(VBIG, 4 * D + 4, Bp, Bn)

    pieces = []                                  # (depth, lk, lk1) with lk > lk1 at the scale 2**depth
    stack = [(0, 2, 0)]
    while stack:
        depth, lk, lk1 = stack.pop()
        if accepted(depth, lk, lk1):
            pieces.append((depth, lk, lk1))
            continue
        if depth >= max_depth:
            raise ValueError(f"no certificate near t = {1 - lk / 2 ** depth}")
        mid = lk + lk1                           # (2 lk + 2 lk1) / 2 at the scale 2**(depth + 1)
        stack.append((depth + 1, mid, 2 * lk1))
        stack.append((depth + 1, 2 * lk, mid))
    s = max(d for d, _, _ in pieces)
    scaled = sorted(((lk << (s - d), lk1 << (s - d)) for d, lk, lk1 in pieces), reverse=True)
    cuts = [lk1 for _, lk1 in scaled]
    if [lk for lk, _ in scaled] != [1 << (s + 1)] + cuts[:-1] or cuts[-1] != 0:
        raise AssertionError("the pieces do not form a partition")
    bits = 0
    for lk, lk1 in scaled:
        B1p, B1n = bern(Params(D=D, W=W, aH=aH, V=0, s=s), 0, Hp, Dn, lk, lk1)
        bits = max(bits, B1p.bit_length(), B1n.bit_length())
    P = Params(D=D, W=W, aH=aH, V=bits + 1, s=s)
    return P, cuts
