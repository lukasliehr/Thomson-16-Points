"""Packed natural numbers: the arithmetic of `CAP/Core/Packed.lean`, bit for bit.

A vector `(x_0, ..., x_{n-1})` of naturals below `2**w` is the natural number
`sum(x_j << (w * j))`. Every function here has a Lean definition of the same name that
performs the same sequence of operations on `Nat`.
"""


def mask(w):
    """`2**w - 1`"""
    return (1 << w) - 1


def slot(w, x, j):
    """Slot `j` of the packed vector `x` with slot width `w`."""
    return (x >> (w * j)) & mask(w)


from functools import lru_cache

@lru_cache(maxsize=256)
def ones(w, n):
    """The packed vector `(1, ..., 1)` of length `n`."""
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)


def pack(w, values):
    """Pack a list of naturals below `2**w`. (Generator side only: Lean never packs.)"""
    x = 0
    for j, v in enumerate(values):
        if not 0 <= v < (1 << w):
            raise ValueError(f"slot value out of range: {v} for width {w}")
        x |= v << (w * j)
    return x


def unpack(w, x, n):
    """The first `n` slots of `x`. (Generator side only.)"""
    return [slot(w, x, j) for j in range(n)]


def monus(a, b):
    """Truncated subtraction on naturals, as `Nat.sub`."""
    return a - b if a >= b else 0
