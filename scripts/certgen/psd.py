"""E2, positive definiteness: witness generation and the reference checker.

Statement. Let `X` be an upper triangular array of integers `X[i][j]`, `i <= j < n`, and let `G`
be the symmetric matrix with `G[i][i] = 2 X[i][i]` and `G[i][j] = G[j][i] = X[i][j]` for `i < j`.
Then `G` is positive definite.

Witness. An integer lower triangular matrix `L` and exponents `p2`, `e` such that, with
`R = 2**p2 * G - L L^T`,

    |R[i][j]| <= 2**e   for i < j,        R[i][i] > (n - 1) * 2**e   for all i.

Then `R` is strictly diagonally dominant with positive diagonal, hence positive definite, and
`2**p2 * G = L L^T + R` is positive definite. The checker verifies the two displayed conditions.
It multiplies and compares; it does not divide, take square roots or pivot.

Data layout (slot width `w`, see `packed.py`): two natural numbers.
    rows  concatenation of the rows i = 0, ..., n-1; row i has the n - i slots
          `X[i][j] + 2**(a-1)`, j = i, ..., n-1
    cols  concatenation of the columns k = 0, ..., n-1; column k has the n - k slots
          `L[j][k] + 2**(aL-1)`, j = k, ..., n-1

`check` mirrors `CAP.PSD.check` of `CAP/PSD/Kernel.lean` operation by operation.
"""
from dataclasses import dataclass
from math import isqrt

from .packed import mask, monus, ones, pack, slot


@dataclass(frozen=True)
class Params:
    n: int    # order of the matrix
    w: int    # slot width
    a: int    # data bits:   0 <= X + 2**(a-1) < 2**a
    aL: int   # factor bits: 0 <= L + 2**(aL-1) < 2**aL
    p2: int   # scale 2**p2
    e: int    # off-diagonal bound 2**e
    nb: int   # n < 2**nb


def params_ok(P):
    """The inequalities between the parameters under which no slot overflows."""
    return (P.n < (1 << P.nb)
            and 1 <= P.a and 1 <= P.aL
            and P.p2 + P.a + 4 <= P.w
            and 2 * P.aL + P.nb + 4 <= P.w
            and P.e + 3 <= P.w)


def col_go(w, mw, stack):
    """`U = sum l_k * tau_k`, `V = sum tau_k`, where `tau_k` is column `k` shifted to row `i`
    and `l_k` its lowest slot. `stack` lists the columns `i, i-1, ..., 0`."""
    U = V = 0
    sh = 0
    for lam in stack:
        tau = lam >> sh
        U += (tau & mw) * tau
        V += tau
        sh += w
    return U, V


def row_ok(P, rho, lam, stack, i):
    w, mw = P.w, mask(P.w)
    on = ones(w, P.n) >> (w * i)          # ones(w, n - i)
    on1 = on >> w                         # ones(w, m - 1)
    beta, betaL = 1 << (P.a - 1), 1 << (P.aL - 1)
    H = 1 << (w - 1)
    U, V = col_go(w, mw, stack)
    sigma = V & mw
    # A - B = R restricted to row i, columns j >= i (slot j - i); all slots of A, B below 2**(w-2).
    A = (rho << P.p2) + betaL * V + (betaL * sigma) * on + ((rho & mw) << P.p2)
    B = U + ((i + 1) * betaL * betaL + (beta << P.p2)) * on + (beta << P.p2)
    data_ok = (rho & (((1 << w) - (1 << P.a)) * on) == 0
               and lam & (((1 << w) - (1 << P.aL)) * on) == 0)
    diag_ok = (B & mw) + ((P.n - 1) << P.e) + 1 <= (A & mw)
    # slots of Z: R[i][j] + 2**e + H for j > i; the test says 0 <= R[i][j] + 2**e < 2**(e+1)
    Z = monus((A >> w) + (H + (1 << P.e)) * on1, B >> w)
    off_ok = Z & (((1 << w) - (1 << (P.e + 1))) * on1) == H * on1
    return data_ok and diag_ok and off_ok


def check(P, rows, cols):
    """The reference checker: `True` iff the Lean checker accepts."""
    if not params_ok(P):
        return False
    R, C, stack = rows, cols, []
    for i in range(P.n):
        wm = P.w * (P.n - i)
        rho, lam = R & mask(wm), C & mask(wm)
        stack = [lam] + stack
        if not row_ok(P, rho, lam, stack, i):
            return False
        R, C = R >> wm, C >> wm
    return R == 0 and C == 0


# --------------------------------------------------------------------------------------------
# Witness generation (not mirrored in Lean)
# --------------------------------------------------------------------------------------------

def _rdiv(a, b):
    """Nearest integer to a / b for b > 0."""
    return (2 * a + b) // (2 * b)


try:                                      # Python 3.12: exact for integers, without a loop of the interpreter
    from math import sumprod as _dot
except ImportError:                       # pragma: no cover
    def _dot(p, q):
        return sum(x * y for x, y in zip(p, q))


def _cholesky(A, n):
    """Integer Cholesky factor `L` (lower triangular) of the symmetric integer matrix `A`
    (given by its lower triangle `A[i][j]`, `j <= i`), or `None` if a pivot is not positive."""
    L = [[0] * n for _ in range(n)]
    for j in range(n):
        Lj = L[j]
        pj = Lj[:j]
        d = A[j][j] - _dot(pj, pj)
        if d <= 0:
            return None
        r = isqrt(d)
        if r == 0:
            return None
        Lj[j] = r
        r2 = 2 * r
        for i in range(j + 1, n):
            Li = L[i]
            Li[j] = (2 * (A[i][j] - _dot(Li[:j], pj)) + r) // r2      # `_rdiv`
    return L


def _residual(G, L, n, p2):
    """`R = 2**p2 * G - L L^T`: diagonal and the largest absolute off-diagonal entry."""
    diag, off = [], 0
    for i in range(n):
        Li = L[i]
        for j in range(i + 1):
            r = (G[i][j] << p2) - _dot(Li[:j + 1], L[j][:j + 1])
            if i == j:
                diag.append(r)
            else:
                off = max(off, abs(r))
    return diag, off


def _smallest(works, m, start):
    """An index `i < m` at which `works` returns a result, such that `works(i - 1)` is `None` or
    `i = 0`. The search starts at `start`, moves away from it with steps of doubling length until
    the answer changes, and bisects. Returns `(i, result)`, or `None` if `works` fails from `start`
    up to `m - 1`. If `works` is monotone, `i` is the smallest index that works."""
    start = min(max(start, 0), m - 1)
    r = works(start)
    if r is not None:
        best, lo, hi = (start, r), 0, start - 1
        step, idx = 1, start - 1
        while idx >= 0:
            r = works(idx)
            if r is None:
                lo = idx + 1
                break
            best, hi = (idx, r), idx - 1
            if idx == 0:
                break
            step *= 2
            idx = max(idx - step, 0)
    else:
        best, lo, hi = None, start + 1, m - 1
        step, idx = 1, start + 1
        while idx < m:
            r = works(idx)
            if r is not None:
                best, hi = (idx, r), idx - 1
                break
            lo = idx + 1
            if idx == m - 1:
                break
            step *= 2
            idx = min(idx + step, m - 1)
        if best is None:
            return None
    while lo <= hi:
        mid = (lo + hi) // 2
        r = works(mid)
        if r is not None:
            best, hi = (mid, r), mid - 1
        else:
            lo = mid + 1
    return best


def make_witness(X, a, w_min=0, p2_values=range(0, 129, 2), q_values=range(8, 161, 4), search="linear"):
    """Find `(Params, L)` for the upper triangular integer array `X` (`X[i][j - i]`, `j >= i`).

    The factor is the integer Cholesky factor of `2**p2 * G - D`, where `D` is the diagonal of
    `2**p2 * G` shifted right by `q` bits. The smallest `p2` that works is taken, then the
    smallest slot width. Raises `ValueError` if `G` is not positive definite at these precisions.

    With `search="linear"` the values of `p2` are tried in increasing order, and for each of them
    the values of `q` in increasing order. With `search="bisect"` the smallest `p2` that works is
    located by bisection, under the assumption that all larger values work as well. With
    `search="hint"` the search is the following.

    * The smallest shift `q` for which the factorization succeeds depends on the matrix and hardly
      on `p2`. It is located once, by bisection, at the largest `p2`; at any other `p2` the values
      of `q` are tried from this one on.
    * The first `p2` that is tried is an estimate: the rounding of the factor changes an entry of
      `L L^T` by about `2**(p2/2) * sqrt(max G[i][i])`, and the diagonal of the residual is about
      `2**(p2 - q) * G[i][i]`. From there the smallest value that works is located by steps of
      doubling length and bisection.

    If an assumption fails, `"bisect"` and `"hint"` may return a larger `p2` than necessary, which
    is a valid witness with more bits; if `"hint"` finds no witness, the linear search decides. The
    reference checker decides in every case.
    """
    n = len(X)
    nb = max(1, n.bit_length())
    G = [[(2 * X[j][0] if i == j else X[j][i - j]) for j in range(i + 1)] for i in range(n)]  # lower triangle
    qs = list(q_values)

    def factor(p2, q):
        A = [[(G[i][j] << p2) - (((G[i][i] << p2) >> q) if i == j else 0) for j in range(i + 1)]
             for i in range(n)]
        return _cholesky(A, n)

    def attempt(p2, q_from=0):
        for q in qs[q_from:]:
            L = factor(p2, q)
            if L is None:
                continue                      # shift too large for this matrix: decrease it
            diag, off = _residual(G, L, n, p2)
            e = max(off, 1).bit_length()      # off <= 2**e - 1
            if min(diag) > (n - 1) << e:
                aL = max(abs(x) for row in L for x in row).bit_length() + 2
                w = max(w_min, p2 + a + 4, 2 * aL + nb + 4, e + 3)
                return Params(n=n, w=w, a=a, aL=aL, p2=p2, e=e, nb=nb), L
            return None                       # a smaller shift only weakens the diagonal: raise p2
        return None

    values = list(p2_values)
    if search == "hint":
        gd = [G[i][i] for i in range(n)]
        if min(gd) > 0:
            found = _smallest(lambda k: factor(values[-1], qs[k]), len(qs), 2)
            if found is not None:
                k = found[0]
                est = 2 * (qs[k] + (n - 1).bit_length()) + max(gd).bit_length() - 2 * min(gd).bit_length() + 4
                start = next((i for i, v in enumerate(values) if v >= est), len(values) - 1)
                best = _smallest(lambda i: attempt(values[i], k), len(values), start)
                if best is not None:
                    return best[1]
        search = "linear"
    if search == "linear":
        for p2 in values:
            res = attempt(p2)
            if res is not None:
                return res
        raise ValueError("no positive definiteness witness found")
    if search != "bisect":
        raise ValueError("unknown search")
    lo, hi, best = 0, len(values) - 1, None   # the smallest index that works lies in [lo, hi]
    step = 4
    idx = 0
    while idx <= hi:                          # doubling until a value works
        res = attempt(values[idx])
        if res is not None:
            best, hi = res, idx - 1
            break
        lo = idx + 1
        idx = min(idx + step, hi) if idx < hi else hi + 1
        step *= 2
    if best is None:
        raise ValueError("no positive definiteness witness found")
    while lo <= hi:
        mid = (lo + hi) // 2
        res = attempt(values[mid])
        if res is not None:
            best, hi = res, mid - 1
        else:
            lo = mid + 1
    return best


def _concat(w, vectors):
    """Concatenate packed vectors given as lists of slot values."""
    return pack(w, [v for vec in vectors for v in vec])


def pack_cols(P, L):
    """The factor as one number: the columns `k = 0, ..., n - 1`, each from the diagonal down."""
    bL = 1 << (P.aL - 1)
    return _concat(P.w, [[L[j][k] + bL for j in range(k, P.n)] for k in range(P.n)])


def pack_rows(w, a, X):
    """The data as one number: the rows `i = 0, ..., n - 1`, each from the diagonal on."""
    b = 1 << (a - 1)
    return _concat(w, [[x + b for x in row] for row in X])


# ---- a matrix of the form `K B^T B - gamma I`: the reference of `CAP/PSD/Gram.lean` ---------------------------
#
# The columns of `B` are packed numbers with `n` slots of the width `wc`; slot `r` of column `j` is
# `B[r][j] + beta`, below `2**m`. `gram_b` tests that the upper triangle stored in `rows` (layout and offset of
# the checker of E2 with the parameters `P`) is that of `K B^T B - gamma I`, with the diagonal halved. A scalar
# product of two columns is one slot of one product of two packed numbers.

def rev_p(w, x, n):
    """The packed number with the first `n` slots of `x` in the reverse order."""
    out = 0
    for r in range(n):
        out = (out << w) + slot(w, x, r)
    return out


def dot_p(w, n, x, yrev):
    """The scalar product of the vectors of `x` and of `y`, from `x` and the reverse of `y`."""
    return slot(w, x * yrev, monus(n, 1))


def col_ok(w, n, m, c):
    return c < (1 << (w * n)) and (c & (monus(1 << w, 1 << m) * ones(w, n))) == 0


def triples(w, n, cols):
    return [(c, rev_p(w, c, n), dot_p(w, n, c, ones(w, n))) for c in cols]


def off_t(w, n, K, beta, nb2, half, x, y, e):
    return e + K * (beta * (x[2] + y[2])) == half + K * (dot_p(w, n, x[0], y[1]) + nb2)


def diag_t(w, n, K, beta, nb2, half, gamma, x, e):
    return 2 * e + K * (beta * (x[2] + x[2])) + gamma == 2 * half + K * (dot_p(w, n, x[0], x[1]) + nb2)


def gram_go(wr, rows, dg, og, l, m, off):
    for i, x in enumerate(l):
        if not dg(x, slot(wr, rows, off)):
            return False
        for k, y in enumerate(l[i + 1:]):
            if not og(x, y, slot(wr, rows, off + 1 + k)):
                return False
        off, m = off + m, monus(m, 1)
    return True


def gram_b(P, wc, m, K, beta, gamma, cols, rows):
    n = P.n
    if not (len(cols) == n and 1 <= n and 1 <= P.a and n < (1 << P.nb) and 2 * m + P.nb <= wc):
        return False
    if not all(col_ok(wc, n, m, c) for c in cols):
        return False
    nb2, half = n * (beta * beta), 1 << monus(P.a, 1)
    return gram_go(P.w, rows, lambda x, e: diag_t(wc, n, K, beta, nb2, half, gamma, x, e),
                   lambda x, y, e: off_t(wc, n, K, beta, nb2, half, x, y, e), triples(wc, n, cols), n, 0)
