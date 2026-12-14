"""T8, typed three-point certificates: the conversion into the normal form with factors.

    python -m certgen.s3n9_wsos CERT.json [--bits 60] > record.json

A typed certificate of the source (`S3N9_archive/reviews/opus/R03/C_cells/certs/*.json`) contains,
for every triple type, the identity

    lambda = sum_blocks g * b^T M b                                   in Q[u, v, t],

where `lambda` is defined by the pair polynomials, the shares, the rooted blocks and a constant
(Section 3 of the paper of the source; `rv1_t3_recheck.py` of the source is the definition that
this file follows), every `g` is a product of generators that are nonnegative on the domain of
the type, and every `M` is positive semidefinite. Most blocks have order one: they are the terms
`|c| (1 +- T_i T_j T_k)` of the Chebyshev expansion of a residual on the box of the type.

The normal form of a triple type consists of
* the polynomial `lambda`,
* for every block that does not belong to the residual: the weight `g` and integer polynomials `xi_1, ..., xi_n`
  with a scale `sigma`, such that `sigma * g * sum_i xi_i^2` is close to the block (`xi = L^T b`
  for an integer factor `L` of the matrix); such a term is a sum of squares by its form,
* a number `eps >= 0` with

      sum_{k != 0} |c_k(R)| <= c_0(R) + eps,   R = lambda - sum_blocks sigma g sum_i xi_i^2,

  for the coefficients `c_k(R)` of `R` in the products of the Chebyshev polynomials of the box.
  Since `|T_k| <= 1` on `[-1, 1]`, this gives `R >= -eps` on the box, hence `lambda >= -eps` on
  the domain. The bound of the certificate falls by `sum_types N_type * eps_type`.

No block of the residual is used: they are replaced by the one inequality. This
file computes the normal form exactly (rational arithmetic of FLINT; the factors with mpmath) and
reports the sizes and the new bound. It is the reference for a checker; it is not a checker for
the kernel.
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
from math import comb

from flint import fmpq, fmpq_mpoly_ctx

CTX = fmpq_mpoly_ctx.get(("u", "v", "t"), "lex")
U, V, T = CTX.gens()
ONE = CTX.from_dict({(0, 0, 0): 1})
ZERO = CTX.from_dict({})


def rat(x):
    if isinstance(x, int):
        return fmpq(x)
    if "/" in x:
        p, q = x.split("/")
        return fmpq(int(p), int(q))
    return fmpq(int(x))


def poly(d):
    out = {}
    for k, c in d.items():
        e = tuple(int(x) for x in k.split(","))
        out[e] = out.get(e, fmpq(0)) + rat(c)
    return CTX.from_dict({e: c for e, c in out.items() if c != 0})


def matrix(spec):
    """The full matrix of a block, and for the form `N R N^T` the pair `(N, R)`."""
    if isinstance(spec, list):
        return [[rat(x) for x in row] for row in spec], None
    R = [[rat(x) for x in row] for row in spec["red"]]
    N = [[rat(x) for x in row] for row in spec["N"]]
    return None, (N, R)


def uni(cs, x):
    out, pw = ZERO, ONE
    for c in cs:
        if c != 0:
            out += c * pw
        pw = pw * x
    return out


def left_sides(J):
    """`lambda` for every triple type, the numbers `N_type`, and the bound `e` of the certificate."""
    cfg = J["config"]
    D = cfg["D"]; d = D // 2
    n = cfg["class_sizes"]; q = len(n)
    ptypes = [(a, b) for a, b in combinations_with_replacement(range(q), 2) if a != b or n[a] >= 2]
    ttypes = [tr for tr in combinations_with_replacement(range(q), 3) if all(tr.count(r) <= n[r] for r in range(q))]
    A = T - U * V
    W = (1 - U * U) * (1 - V * V)
    Q = [ONE, A]
    for k in range(1, d):
        Q.append((fmpq(2 * k + 1) * A * Q[k] - fmpq(k) * W * Q[k - 1]) * fmpq(1, k + 1))
    Q = Q[:d + 1]
    F = {}
    for a in range(q):
        for k in range(d + 1):
            full, fac = matrix(J["root_blocks"]["F_%d_%d" % (a, k)])
            if full is None:
                N, R = fac
                m = len(N)
                full = [[sum(N[i][x] * R[x][y] * N[j][y] for x in range(len(R)) for y in range(len(R)) if N[i][x] != 0 and N[j][y] != 0)
                         for j in range(m)] for i in range(m)] if R else [[fmpq(0)] * m for _ in range(m)]
            F[a, k] = full
    up, vp = [ONE], [ONE]
    for i in range(d):
        up.append(up[-1] * U); vp.append(vp[-1] * V)
    s = {}
    for a in range(q):
        for b in range(q):
            for c in range(q):
                acc = ZERO
                for k in range(d + 1):
                    m = d - k + 1
                    rad = ZERO
                    for i in range(m):
                        for j in range(m):
                            x = F[a, k][b * m + i][c * m + j]
                            if x != 0:
                                rad += x * up[i] * vp[j]
                    acc += rad * Q[k]
                s[a, b, c] = acc
    var = J["variables"]
    vec = lambda name: [rat(x) for x in var[name]]
    sub = lambda p, a, b, c: p.compose(a, b, c)
    share = {}
    for a, b in ptypes:
        H = vec("H_%d_%d" % (a, b))
        r_ab = sub(s[a, a, b], ONE, U, U) + sub(s[a, b, a], U, ONE, U) + sub(s[a, b, b], U, U, ONE)
        r_ba = sub(s[b, b, a], ONE, U, U) + sub(s[b, a, b], U, ONE, U) + sub(s[b, a, a], U, U, ONE)
        mult = {c: n[c] - (c == a) - (c == b) for c in range(q)}
        avail = [c for c in range(q) if mult[c] > 0]
        last = max(avail)
        rest = uni(H, U) - r_ab - r_ba
        for c in avail:
            if c != last:
                share[a, b, c] = uni(vec("p_%d_%d_%d" % (a, b, c)), U)
                rest -= mult[c] * share[a, b, c]
        share[a, b, last] = rest * fmpq(1, mult[last])
    sh = lambda a, b, c: share[min(a, b), max(a, b), c]
    e = fmpq(0)
    for a in range(q):
        e -= n[a] * sub(s[a, a, a], ONE, ONE, ONE).to_dict().get((0, 0, 0), fmpq(0))
    lam, count = {}, {}
    for tr in ttypes:
        a, b, c = tr
        N = 1
        for r in range(q):
            N *= comb(n[r], tr.count(r))
        cabc = vec("c_%d_%d_%d" % tr)[0]
        e += N * cabc
        Vabc = 2 * (s[a, b, c] + sub(s[b, a, c], U, T, V) + sub(s[c, a, b], V, T, U))
        lam[tr] = sh(a, b, c) + sub(sh(a, c, b), V, ZERO, ZERO) + sub(sh(b, c, a), T, ZERO, ZERO) - Vabc - cabc
        count[tr] = N
    return lam, count, e


def cheb_coefficients(R, box):
    """The coefficients of `R` in the products `T_i(x) T_j(y) T_k(z)` of the box: {(i, j, k): fmpq}."""
    sub = []
    for g, (lo, hi) in zip((U, V, T), box):
        sub.append((lo + hi) / 2 + (hi - lo) / 2 * g)
    P = R.compose(*sub)
    # x^n = sum_k c[n][k] T_k(x)
    D = max((max(e) for e in P.to_dict()), default=0)
    c = [[fmpq(0)] * (D + 1) for _ in range(D + 1)]
    for n in range(D + 1):
        for k in range(n, -1, -2):
            c[n][k] = fmpq(comb(n, (n - k) // 2), 2 ** n if k == 0 else 2 ** (n - 1))
    out = {}
    for (a, b, cc), r in P.to_dict().items():
        for i in range(a, -1, -2):
            for j in range(b, -1, -2):
                for k in range(cc, -1, -2):
                    key = (i, j, k)
                    out[key] = out.get(key, fmpq(0)) + r * c[a][i] * c[b][j] * c[cc][k]
    return out


def deficit(R, box):
    """`sum_{k != 0} |c_k(R)| - c_0(R)` on the box."""
    ch = cheb_coefficients(R, box)
    return sum((abs(v) for k, v in ch.items() if k != (0, 0, 0)), fmpq(0)) - ch.get((0, 0, 0), fmpq(0))


def factor(M, bits):
    """An integer lower triangular `L` and `s` with `L L^T` close to `4^s M`; entries below `2^bits`."""
    import mpmath as mp
    mp.mp.prec = 400
    n = len(M)
    A = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = mp.mpf(int(M[i][j].p)) / mp.mpf(int(M[i][j].q))
    Lf = mp.cholesky(A)
    big = max(abs(Lf[i, j]) for i in range(n) for j in range(i + 1))
    s = bits - 1 - int(mp.ceil(mp.log(big, 2)))
    L = [[int(mp.nint(mp.ldexp(Lf[i, j], s))) if j <= i else 0 for j in range(n)] for i in range(n)]
    return L, s


def convert(path, bits=60, log=None):
    t0 = time.time()
    J = json.load(open(path))
    cfg = J["config"]
    lam, count, e = left_sides(J)
    assert e == rat(J["certified_bound"]), "the bound of the file is not the bound of its data"
    cuts = {tuple(int(x) for x in k.split(",")): [poly(p) for p in lst] for k, lst in cfg.get("extra_cuts", {}).items()}
    types, loss = [], fmpq(0)
    for tr in lam:
        box = []
        for i, j in ((0, 1), (0, 2), (1, 2)):
            lo, hi = (rat(y) for y in cfg["pair_bounds"]["%d,%d" % tuple(sorted((tr[i], tr[j])))])
            box.append((lo, hi))
        blocks = J["SOS"]["T_%d_%d_%d" % tr]
        exact, approx = lam[tr], lam[tr]            # lambda minus the blocks of order >= 2: exact, and with factors
        seen, cols, entries, maxbits, nb, n1 = {}, 0, 0, 0, 0, 0
        for blk in blocks:
            full, fac = matrix(blk["matrix"])
            g = poly(blk["g"])
            basis = [poly(z) for z in blk["basis"]]
            if fac is not None:
                N, R = fac
                # b^T N R N^T b: the basis N^T b with the matrix R
                basis = [sum((N[i][x] * basis[i] for i in range(len(N)) if N[i][x] != 0), ZERO) for x in range(len(R))]
                full = R
            n = len(full)
            if n == 0:
                continue
            if blk.get("name", "").startswith("residual"):
                assert n == 1
                n1 += 1
                continue                              # a block of the residual: replaced by the inequality
            quad = ZERO
            for i in range(n):
                w = ZERO
                for j in range(n):
                    if full[i][j] != 0:
                        w += full[i][j] * basis[j]
                quad += basis[i] * w
            exact -= g * quad
            key = json.dumps(blk["matrix"], sort_keys=True)
            if key not in seen:
                seen[key] = factor(full, bits)
            L, s = seen[key]
            sq = ZERO
            for i in range(n):
                xi = sum((L[j][i] * basis[j] for j in range(i, n) if L[j][i] != 0), ZERO)
                sq += xi * xi
            approx -= g * sq * fmpq(1, 4 ** s)
            nb += 1; cols += n; entries += n * (n + 1) // 2
            maxbits = max(maxbits, max(abs(x).bit_length() for row in L for x in row))
        d_exact, d_fac = deficit(exact, box), deficit(approx, box)
        eps = max(d_fac, fmpq(0))
        loss += count[tr] * eps
        types.append({"type": list(tr), "triples": count[tr], "blocks": nb, "distinct_matrices": len(seen),
                      "blocks_order_one": n1, "columns": cols, "factor_entries": entries, "factor_bits": maxbits,
                      "deficit_exact": float(Fr(int(d_exact.p), int(d_exact.q))),
                      "deficit_exact_is_zero": bool(d_exact == 0), "eps": float(Fr(int(eps.p), int(eps.q)))})
        if log:
            log(f"  type {tr}: {nb} blocks, {cols} columns, {n1} residual blocks, deficit of the source {float(Fr(int(d_exact.p), int(d_exact.q))):.3e}, "
                f"eps {types[-1]['eps']:.3e}, elapsed {time.time() - t0:.1f} s")
    new = e - loss
    f = lambda x: float(Fr(int(x.p), int(x.q)))
    return {"kind": "s3n9-wsos-convert", "name": os.path.basename(path).replace("_residual_exact.json", ""),
            "class_sizes": cfg["class_sizes"], "D": cfg["D"], "bits": bits, "triple_types": len(types),
            "bound_source": f(e), "margin_source": f(e - fmpq(35, 2)), "loss": f(loss), "bound_normal_form": f(new),
            "margin_normal_form": f(new - fmpq(35, 2)), "valid": bool(new > fmpq(35, 2)),
            "blocks": sum(t["blocks"] for t in types), "distinct_matrices": sum(t["distinct_matrices"] for t in types),
            "blocks_order_one": sum(t["blocks_order_one"] for t in types), "columns": sum(t["columns"] for t in types),
            "factor_entries": sum(t["factor_entries"] for t in types), "factor_bits": max(t["factor_bits"] for t in types),
            "source_bytes": os.path.getsize(path), "seconds": round(time.time() - t0, 1), "types": types,
            "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}


# --------------------------------------------------------------------------------------------
# The complete normal form: every datum is an integer with a dyadic scale
# --------------------------------------------------------------------------------------------
#
# * Rooted blocks: `F^a_k = Y Y^T / 4^sF` with an integer matrix `Y` (`Y = N * chol(R)` rounded for
#   a block `N R N^T` of the source). Positive semidefinite by its form.
# * Pair polynomials and shares: those of the source, which are dyadic; the last share of a pair
#   type follows from the share equation, as in the source.
# * Blocks of a triple type: `g_int * sum_i xi_i^2 / 4^s` with the integer polynomial
#   `g_int = den * g` and `xi = L^T b_int`, where `L` is an integer factor of `M / (den * db^2)`.
# * The constant of a triple type is chosen: the largest dyadic number `c'` for which the residual
#   `R = lambda - blocks` satisfies `sum_{k != 0} |c_k(R)| <= c_0(R)` on the dyadic box `J'` that
#   contains the box of the type (end points rounded outward to `box_bits` binary digits).
# * Bound: `e' = sum_types N_type c'_type - sum_a n_a s_{a;a,a}(1,1,1)`.

def root_factors(J, root_bits):
    """`(Y, sF)`: for every `(a, k)` the integer matrix `Y` with `F^a_k ~ Y Y^T / 4^sF`."""
    import mpmath as mp
    mp.mp.prec = 500
    cfg = J["config"]
    d = cfg["D"] // 2
    q = len(cfg["class_sizes"])
    raw, big = {}, mp.mpf(0)
    for a in range(q):
        for k in range(d + 1):
            full, fac = matrix(J["root_blocks"]["F_%d_%d" % (a, k)])
            n = q * (d - k + 1)
            if fac is None:
                N, R = [[fmpq(int(i == j)) for j in range(n)] for i in range(n)], full
            else:
                N, R = fac
            r = len(R)
            if r == 0:
                raw[a, k] = (n, None)
                continue
            assert len(N) == n and all(x.q == 1 for row in N for x in row)
            A = mp.matrix(r, r)
            for i in range(r):
                for j in range(r):
                    A[i, j] = mp.mpf(int(R[i][j].p)) / mp.mpf(int(R[i][j].q))
            Lf = mp.cholesky(A)
            Nm = mp.matrix(n, r)
            for i in range(n):
                for j in range(r):
                    Nm[i, j] = mp.mpf(int(N[i][j].p))
            Yf = Nm * Lf
            raw[a, k] = (n, Yf)
            big = max(big, max(abs(Yf[i, j]) for i in range(n) for j in range(r)))
    sF = root_bits - 1 - int(mp.ceil(mp.log(big, 2)))
    Y = {}
    for key, (n, Yf) in raw.items():
        Y[key] = [] if Yf is None else [[int(mp.nint(mp.ldexp(Yf[i, j], sF))) for j in range(Yf.cols)] for i in range(n)]
        if Yf is None:
            Y[key] = [[] for _ in range(n)]
    return Y, sF


def typed_polys(J, F, extra=False):
    """For rooted blocks `F[a, k]` (matrices of fmpq): `lambda` without its constant for every triple
    type, the numbers of triples, and `sum_a n_a s_{a;a,a}(1,1,1)`. With `extra` also the shares:
    `{(a, b, c): (numerator polynomial in u, m)}` with share = numerator / m, where `m = 1` for a share
    of the file and `m` is the multiplicity of the class for the share that the equation determines."""
    cfg = J["config"]
    D = cfg["D"]; d = D // 2
    n = cfg["class_sizes"]; q = len(n)
    ptypes = [(a, b) for a, b in combinations_with_replacement(range(q), 2) if a != b or n[a] >= 2]
    ttypes = [tr for tr in combinations_with_replacement(range(q), 3) if all(tr.count(r) <= n[r] for r in range(q))]
    A = T - U * V
    W = (1 - U * U) * (1 - V * V)
    Q = [ONE, A]
    for k in range(1, d):
        Q.append((fmpq(2 * k + 1) * A * Q[k] - fmpq(k) * W * Q[k - 1]) * fmpq(1, k + 1))
    Q = Q[:d + 1]
    up, vp = [ONE], [ONE]
    for i in range(d):
        up.append(up[-1] * U); vp.append(vp[-1] * V)
    s = {}
    for a in range(q):
        for b in range(q):
            for c in range(q):
                acc = ZERO
                for k in range(d + 1):
                    m = d - k + 1
                    rad = ZERO
                    for i in range(m):
                        for j in range(m):
                            x = F[a, k][b * m + i][c * m + j]
                            if x != 0:
                                rad += x * up[i] * vp[j]
                    acc += rad * Q[k]
                s[a, b, c] = acc
    var = J["variables"]
    vec = lambda name: [rat(x) for x in var[name]]
    sub = lambda p, a, b, c: p.compose(a, b, c)
    share, parts = {}, {}
    for a, b in ptypes:
        H = vec("H_%d_%d" % (a, b))
        r_ab = sub(s[a, a, b], ONE, U, U) + sub(s[a, b, a], U, ONE, U) + sub(s[a, b, b], U, U, ONE)
        r_ba = sub(s[b, b, a], ONE, U, U) + sub(s[b, a, b], U, ONE, U) + sub(s[b, a, a], U, U, ONE)
        mult = {c: n[c] - (c == a) - (c == b) for c in range(q)}
        avail = [c for c in range(q) if mult[c] > 0]
        last = max(avail)
        rest = uni(H, U) - r_ab - r_ba
        for c in avail:
            if c != last:
                share[a, b, c] = uni(vec("p_%d_%d_%d" % (a, b, c)), U)
                parts[a, b, c] = (share[a, b, c], 1)
                rest -= mult[c] * share[a, b, c]
        share[a, b, last] = rest * fmpq(1, mult[last])
        parts[a, b, last] = (rest, mult[last])
    sh = lambda a, b, c: share[min(a, b), max(a, b), c]
    diag = fmpq(0)
    for a in range(q):
        diag += n[a] * sub(s[a, a, a], ONE, ONE, ONE).to_dict().get((0, 0, 0), fmpq(0))
    lam0, count = {}, {}
    for tr in ttypes:
        a, b, c = tr
        N = 1
        for r in range(q):
            N *= comb(n[r], tr.count(r))
        Vabc = 2 * (s[a, b, c] + sub(s[b, a, c], U, T, V) + sub(s[c, a, b], V, T, U))
        lam0[tr] = sh(a, b, c) + sub(sh(a, c, b), V, ZERO, ZERO) + sub(sh(b, c, a), T, ZERO, ZERO) - Vabc
        count[tr] = N
    if extra:
        return lam0, count, diag, {"parts": parts, "Q": Q}
    return lam0, count, diag


def int_factor(M, den, bits):
    """Integer lower triangular `L` and `s` with `L L^T ~ 4^s M / den` and entries below `2^(bits-1)`."""
    import mpmath as mp
    mp.mp.prec = 500
    n = len(M)
    A = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = mp.mpf(int(M[i][j].p)) / mp.mpf(int(M[i][j].q)) / den
    Lf = mp.cholesky(A)
    big = max(abs(Lf[i, j]) for i in range(n) for j in range(i + 1))
    s = bits - 1 - int(mp.ceil(mp.log(big, 2)))
    return [[int(mp.nint(mp.ldexp(Lf[i, j], s))) if j <= i else 0 for j in range(n)] for i in range(n)], s


def dyadic_box(lo, hi, m):
    """The smallest interval with end points in `2^-m Z` that contains `[lo, hi]`."""
    fl = lambda x: fmpq((int(x.p) << m) // int(x.q), 1 << m)
    ce = lambda x: fmpq(-((-(int(x.p) << m)) // int(x.q)), 1 << m)
    return fl(lo), ce(hi)


def normal_form(path, bits=32, root_bits=44, box_bits=14, const_bits=80):
    """The complete normal form of a typed certificate, exactly: the data and its bound."""
    from math import lcm
    t0 = time.time()
    J = json.load(open(path))
    cfg = J["config"]
    n = cfg["class_sizes"]; q = len(n); D = cfg["D"]; d = D // 2
    # the source
    lam_src, count, e_src = left_sides(J)
    # rooted blocks in factor form
    Y, sF = root_factors(J, root_bits)
    F = {}
    for (a, k), Ym in Y.items():
        nn = len(Ym)
        r = len(Ym[0]) if nn and Ym[0] else 0
        F[a, k] = [[fmpq(sum(Ym[i][x] * Ym[j][x] for x in range(r)), 4 ** sF) for j in range(nn)] for i in range(nn)]
    lam0, count, diag = typed_polys(J, F)
    types, e_new = [], -diag
    for tr in lam0:
        box, dbox = [], []
        for i, j in ((0, 1), (0, 2), (1, 2)):
            lo, hi = (rat(y) for y in cfg["pair_bounds"]["%d,%d" % tuple(sorted((tr[i], tr[j])))])
            box.append((lo, hi)); dbox.append(dyadic_box(lo, hi, box_bits))
        R0, seen, blocks = lam0[tr], {}, []
        for blk in J["SOS"]["T_%d_%d_%d" % tr]:
            if blk.get("name", "").startswith("residual"):
                continue
            full, fac = matrix(blk["matrix"])
            g = poly(blk["g"])
            basis = [poly(z) for z in blk["basis"]]
            if fac is not None:
                N, R = fac
                basis = [sum((N[i][x] * basis[i] for i in range(len(N)) if N[i][x] != 0), ZERO) for x in range(len(R))]
                full = R
            if not full:
                continue
            dg = lcm(*[int(c.q) for c in g.to_dict().values()])
            db = lcm(*[int(c.q) for b in basis for c in b.to_dict().values()])
            key = (json.dumps(blk["matrix"], sort_keys=True), dg, db)
            if key not in seen:
                seen[key] = int_factor(full, dg * db * db, bits)
            L, s = seen[key]
            nb = len(L)
            sq = ZERO
            for i in range(nb):
                xi = sum((L[j][i] * (basis[j] * db) for j in range(i, nb) if L[j][i] != 0), ZERO)
                sq += xi * xi
            R0 -= (g * dg) * sq * fmpq(1, 4 ** s)
            blocks.append((nb, s))
        ch = cheb_coefficients(R0, dbox)
        cmax = ch.get((0, 0, 0), fmpq(0)) - sum((abs(v) for k, v in ch.items() if k != (0, 0, 0)), fmpq(0))
        cnew = fmpq((int(cmax.p) << const_bits) // int(cmax.q), 1 << const_bits)      # rounded down
        e_new += count[tr] * cnew
        csrc = rat(J["variables"]["c_%d_%d_%d" % tr][0])
        types.append({"type": list(tr), "triples": count[tr], "blocks": len(blocks), "columns": sum(b[0] for b in blocks),
                      "constant_loss": float(Fr(int((csrc - cnew).p), int((csrc - cnew).q)))})
    f = lambda x: float(Fr(int(x.p), int(x.q)))
    return {"kind": "s3n9-normal-form", "name": os.path.basename(path).replace("_residual_exact.json", "").replace("_exact.json", ""),
            "class_sizes": n, "D": D, "bits": bits, "root_bits": root_bits, "box_bits": box_bits, "root_scale": sF,
            "triple_types": len(types), "bound_source": f(e_src), "margin_source": f(e_src - fmpq(35, 2)),
            "bound_normal_form": f(e_new), "margin_normal_form": f(e_new - fmpq(35, 2)), "loss": f(e_src - e_new),
            "valid": bool(e_new > fmpq(35, 2)), "root_columns": sum(len(Ym[0]) if Ym and Ym[0] else 0 for Ym in Y.values()),
            "blocks": sum(t["blocks"] for t in types), "columns": sum(t["columns"] for t in types),
            "source_bytes": os.path.getsize(path), "seconds": round(time.time() - t0, 1), "types": types}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("certificate")
    ap.add_argument("--bits", type=int, default=60)
    ap.add_argument("--full", action="store_true", help="the complete normal form (rooted blocks as factors, dyadic boxes, chosen constants)")
    ap.add_argument("--root-bits", type=int, default=44)
    ap.add_argument("--box-bits", type=int, default=14)
    a = ap.parse_args()
    if a.full:
        r = normal_form(a.certificate, a.bits, a.root_bits, a.box_bits)
        print(json.dumps(r, indent=1))
        print(f"{r['name']}: bits {r['bits']}/{r['root_bits']}, box {r['box_bits']}: bound {r['bound_source']:.9f} -> "
              f"{r['bound_normal_form']:.9f} (loss {r['loss']:.3e}, margin {r['margin_normal_form']:.3e}); valid {r['valid']}; "
              f"{r['seconds']} s", file=sys.stderr)
        sys.exit(0)
    r = convert(a.certificate, a.bits, log=lambda *x: print(*x, file=sys.stderr, flush=True))
    print(json.dumps(r, indent=1))
    print(f"{r['name']}: classes {r['class_sizes']} D {r['D']}: {r['blocks']} blocks ({r['distinct_matrices']} "
          f"distinct), {r['columns']} columns, {r['blocks_order_one']} blocks of the residual dropped; bound {r['bound_source']:.9f} "
          f"-> {r['bound_normal_form']:.9f} (loss {r['loss']:.2e}, margin {r['margin_normal_form']:.3e}); "
          f"valid {r['valid']}; {r['seconds']} s", file=sys.stderr)
