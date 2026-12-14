"""T8, typed three-point certificates: the normal form in the coordinates of the box.

    python -m certgen.s3n9_box CERT.json [--bits 32] [--root-bits 44] [--box-bits 8] > record.json

This is the form that the checker `CAP/Wsos/Kernel.lean` verifies (reference: `certgen/wsos.py`,
leaves: `certgen/s3n9_leaves.py`). It is computed here exactly, with the rational arithmetic of FLINT.

**Coordinates.** A triple type has three pair types, hence three intervals for the inner products
`u`, `v`, `t`. Each interval is enclosed in `[(c - rho) / 2^m, (c + rho) / 2^m]` with integers `rho`
and `c`, and `u = (rho * x + c) / 2^m` with `x` in `[-1, 1]`. All polynomials of a triple type are
written in `x, y, z`.

**Data of a triple type.**
* The left-hand side `lambda` is defined by the data of the certificate: the pair polynomials and the
  shares of the source (dyadic numbers; the share of the last class follows from the share equation),
  the rooted blocks in factor form `F = Y Y^T / 4^sF` with integer matrices `Y`, and a constant.
* For every weight `g` (a product of generators of the domain, with integer coefficients) one
  positive semidefinite matrix in the basis of the monomials of `x, y, z`, given by an upper
  triangular integer factor: the weight carries the squares of the polynomials `xi_i` whose
  coefficients are the columns of the factor. All blocks of the source with the same weight are
  merged into this matrix.
* The residual `R = lambda - sum_g g * sum_i xi_i^2 / 4^s_g` is a polynomial in `x, y, z`. Its
  coefficients `N_k` in the products of Chebyshev polynomials `T_i(x) T_j(y) T_k(z)` satisfy
  `sum_{k != 0} |N_k| <= N_0`. Hence `R >= 0` on the box, and `lambda >= 0` on the domain.
* The constant of the type is the largest one (in the unit of the checker) for which this holds.
  The bound of the certificate is `sum_types N_type * c_type - sum_a n_a * s_{a;a,a}(1, 1, 1)`.

The form also carries the domain as the source declares it: the interval of every pair type
(`pair_bounds`) and, for every triple type, its further inequalities with their families (`cuts`).

The blocks of order one of the residuals of the source are not used.
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt, lcm

from flint import fmpq, fmpq_mat

from . import s3n9_wsos as S
from .s3n9_wsos import ONE, ZERO, T, U, V, poly, rat

PAIRS = ((0, 1), (0, 2), (1, 2))            # the pairs of a triple that carry u, v, t


def layout(D):
    """`(k1, k2, slots)`: the monomial `x^a y^b z^c` of total degree at most `D` stands at the slot
    `a + k1 b + k2 c`; the pair with the smallest `k2` for which this map is injective."""
    ex = [(a, b, c) for a in range(D + 1) for b in range(D + 1 - a) for c in range(D + 1 - a - b)]
    for k2 in range(D + 1, (D + 1) ** 2 + 1):
        for k1 in range(D + 1, k2):
            if len({a + k1 * b + k2 * c for a, b, c in ex}) == len(ex):
                return k1, k2, D * k2 + 1
    raise ValueError("no layout")


def monomials(delta, k1, k2):
    """The exponents of total degree at most `delta`, in the order of their slots."""
    ex = [(a, b, c) for c in range(delta + 1) for b in range(delta + 1 - c) for a in range(delta + 1 - b - c)]
    return sorted(ex, key=lambda e: e[0] + k1 * e[1] + k2 * e[2])


def box_of(lo, hi, m):
    """Integers `(rho, c)` with `rho >= 1` and `[lo, hi]` inside `[(c - rho) / 2^m, (c + rho) / 2^m]`,
    which is inside `[-1, 1]`."""
    one = 1 << m
    L = (int(lo.p) << m) // int(lo.q)
    H = -((-(int(hi.p) << m)) // int(hi.q))
    if (L + H) % 2:
        if H < one:
            H += 1
        else:
            L -= 1
    if H == L:
        H += 1; L -= 1
    assert -one <= L < H <= one, (lo, hi, m)
    return (H - L) // 2, (H + L) // 2


def generator(name, tr, cfg):
    """The generator `name` of the domain of a triple type: a polynomial in `u, v, t`."""
    if name == "one":
        return ONE
    if name == "det":
        return ONE - U * U - V * V - T * T + 2 * U * V * T
    if name[:2] in ("lo", "hi") and name[2:].isdigit():
        i = int(name[2:])
        lo, hi = (rat(y) for y in cfg["pair_bounds"]["%d,%d" % tuple(sorted((tr[PAIRS[i][0]], tr[PAIRS[i][1]])))])
        return (U, V, T)[i] - lo if name[:2] == "lo" else hi - (U, V, T)[i]
    if name.startswith("cut"):
        return poly(cfg["extra_cuts"]["%d,%d,%d" % tr][int(name[3:])])
    raise KeyError(name)


def int_poly(p):
    """`(den, {exponent: int})` with `den * p` the integer polynomial of the dictionary."""
    d = p.to_dict()
    den = lcm(*[int(c.q) for c in d.values()]) if d else 1
    return den, {tuple(int(x) for x in e): int((c * den).p) for e, c in d.items()}


def upper_factor(G, bits, smax, prec=320):
    """Integers `Uc` and `s <= smax`: `Uc[i]` is the column `i` (entries `0, ..., i`) of an upper
    triangular integer matrix `Ui` with `Ui Ui^T` close to `4^s G`, all entries below `2^(bits - 1)` in
    absolute value. `G` is a positive semidefinite matrix of rationals (a list of rows). The factor is
    computed in fixed point with `prec` binary digits, from the last index down."""
    n = len(G)
    a = [[(int(G[i][j].p) << prec) // int(G[i][j].q) for j in range(n)] for i in range(n)]
    Uf = [[0] * n for _ in range(n)]
    for j in range(n - 1, -1, -1):
        d = a[j][j] - (sum(Uf[j][k] * Uf[j][k] for k in range(j + 1, n)) >> prec)
        if d <= 0:
            continue
        r = isqrt(d << prec)
        if r == 0:
            continue
        Uf[j][j] = r
        for i in range(j):
            num = a[i][j] - (sum(Uf[i][k] * Uf[j][k] for k in range(j + 1, n)) >> prec)
            Uf[i][j] = (num << prec) // r
    big = max((abs(x) for row in Uf for x in row), default=0)
    if big == 0:
        return [[0] * (i + 1) for i in range(n)], 0
    s = min(smax, (bits - 1) - (big.bit_length() - prec))          # big * 2^(s - prec) < 2^(bits - 1)
    sh = prec - s
    rnd = (lambda x: (x + (1 << (sh - 1))) >> sh) if sh > 0 else (lambda x: x << (-sh))
    Ui = [[rnd(Uf[i][j]) for j in range(n)] for i in range(n)]
    while max(abs(x) for row in Ui for x in row) >= 1 << (bits - 1):      # rounding reached the limit
        s -= 1; sh += 1
        rnd = lambda x: (x + (1 << (sh - 1))) >> sh
        Ui = [[rnd(Uf[i][j]) for j in range(n)] for i in range(n)]
    return [[Ui[j][i] for j in range(i + 1)] for i in range(n)], s


def cheb_int(P, D):
    """The integers `N_k` with `2^D * P = sum_k N_k T_k1(x) T_k2(y) T_k3(z)` for an integer polynomial
    `P` of total degree at most `D`, given as {exponent: int}."""
    # 2^n x^n = sum_k c[n][k] T_k(x) with integers c[n][k]
    c = [[0] * (D + 1) for _ in range(D + 1)]
    for n in range(D + 1):
        for k in range(n, -1, -2):
            c[n][k] = comb(n, (n - k) // 2) * (1 if k == 0 else 2)
    out = {}
    for (a, b, cc), r in P.items():
        f = r << (D - a - b - cc)
        for i in range(a, -1, -2):
            for j in range(b, -1, -2):
                for k in range(cc, -1, -2):
                    key = (i, j, k)
                    out[key] = out.get(key, 0) + f * c[a][i] * c[b][j] * c[cc][k]
    return {k: v for k, v in out.items() if v != 0}


def convert(path, bits=32, root_bits=44, m=8, log=None, obj=None):
    """The form of a certificate: `(form, record)`. `form` holds the integers that the checker reads. `obj` is
    the certificate as an object in the format of the typed certificates, if it is not read from the file
    (`certgen/s3n9_l0.py` for the untyped certificate)."""
    t0 = time.time()
    J = obj if obj is not None else json.load(open(path))
    cfg = J["config"]
    n = cfg["class_sizes"]; q = len(n); D = cfg["D"]; d = D // 2
    k1, k2, slots = layout(D)
    var = J["variables"]
    lam_src, count, e_src = S.left_sides(J)
    # the rooted blocks in factor form
    Y, sF = S.root_factors(J, root_bits)
    F = {}
    for (a, k), Ym in Y.items():
        nn = len(Ym)
        r = len(Ym[0]) if nn and Ym[0] else 0
        F[a, k] = [[fmpq(sum(Ym[i][x] * Ym[j][x] for x in range(r)), 4 ** sF) for j in range(nn)] for i in range(nn)]
    lam0, count, diag, extra = S.typed_polys(J, F, extra=True)
    parts = extra["parts"]
    # the scale of the pair polynomials and of the shares
    sP = 0
    for name, vec in var.items():
        if name[0] in "Hp":
            for x in vec:
                z = int(rat(x).q)
                assert z & (z - 1) == 0, "a coefficient of a pair polynomial or of a share is not dyadic"
                sP = max(sP, z.bit_length() - 1)
    ints = lambda name: [int((rat(x) * (1 << sP)).p) for x in var[name]]
    A0 = max(sP, 2 * sF)
    K = m * D + A0                      # the unit of a triple type is 1 / (MT * d! * 2^K)
    fd = 1
    for i in range(2, d + 1):
        fd *= i
    mons = {dl: monomials(dl, k1, k2) for dl in range(d + 1)}
    index = {dl: {e: i for i, e in enumerate(mons[dl])} for dl in mons}
    types, e_new, loss_mono = [], -diag, fmpq(0)
    for tr in lam0:
        boxes = []
        for i, j in PAIRS:
            lo, hi = (rat(y) for y in cfg["pair_bounds"]["%d,%d" % tuple(sorted((tr[i], tr[j])))])
            boxes.append(box_of(lo, hi, m))
        maps = [(fmpq(rho, 1 << m) * g + fmpq(c, 1 << m)) for (rho, c), g in zip(boxes, (U, V, T))]
        to_box = lambda p: p.compose(*maps)
        # the shares of the type: (pair, third class, variable)
        a, b, c = tr
        shares, MT = [], 1
        for (pa, pb), third in (((a, b), c), ((a, c), b), ((b, c), a)):
            num, mult = parts[pa, pb, third]
            if "p_%d_%d_%d" % (pa, pb, third) in var:
                assert mult == 1
                shares.append({"kind": "given", "pair": (pa, pb), "third": third, "coef": ints("p_%d_%d_%d" % (pa, pb, third))})
            else:
                mu = {x: n[x] - (x == pa) - (x == pb) for x in range(q)}
                others = [(x, mu[x], ints("p_%d_%d_%d" % (pa, pb, x))) for x in range(q) if mu[x] > 0 and x != third]
                assert mu[third] == mult and all(x < third for x, _, _ in others)
                shares.append({"kind": "elim", "pair": (pa, pb), "third": third, "mult": mult,
                               "H": ints("H_%d_%d" % (pa, pb)), "others": others})
                MT *= mult
        # the weights: all blocks with the same factors are merged
        groups = {}
        for blk in J["SOS"]["T_%d_%d_%d" % tr]:
            if blk.get("name", "").startswith("residual"):
                continue
            groups.setdefault(tuple(blk["factors"]), []).append(blk)
        R0 = to_box(lam0[tr])
        weights, cache = [], {}
        for facs, blks in groups.items():
            gens = [generator(f, tr, cfg) for f in facs if f != "one"]
            g = ONE
            for h in gens:
                g = g * h
            assert g == poly(blks[0]["g"]), ("the weight is not the product of its factors", facs)
            gi = [int_poly(h) for h in gens]                   # (den, integer polynomial) of every factor
            den = 1
            for dn, _ in gi:
                den *= dn
            deg = sum(max(sum(e) for e in ip) for _, ip in gi)
            dl = (D - deg) // 2
            nm = len(mons[dl])
            G = fmpq_mat(nm, nm)
            for blk in blks:
                full, fac = S.matrix(blk["matrix"])
                basis = [poly(z) for z in blk["basis"]]
                if fac is not None:
                    Nm, Rm = fac
                    basis = [sum((Nm[i][x] * basis[i] for i in range(len(Nm)) if Nm[i][x] != 0), ZERO) for x in range(len(Rm))]
                    full = Rm
                nb = len(full)
                if nb == 0:
                    continue
                rows = []
                for bp in basis:
                    key = str(bp)
                    if key not in cache:
                        cache[key] = {tuple(int(x) for x in e): cf for e, cf in to_box(bp).to_dict().items()}
                    row = [fmpq(0)] * nm
                    for e, cf in cache[key].items():
                        row[index[dl][e]] = cf                 # a KeyError here: the basis has a degree above dl
                    rows.append(row)
                Sm = fmpq_mat(nb, nm, [x for row in rows for x in row])
                Mm = fmpq_mat(nb, nb, [x for row in full for x in row])
                G = G + Sm.transpose() * Mm * Sm
            Gl = [[G[i, j] / den for j in range(nm)] for i in range(nm)]
            cols, s = upper_factor(Gl, bits, (K - m * deg) // 2)     # the multiplier 2^(K - m deg - 2 s) is an integer
            # the exact polynomial of the weight
            sq = ZERO
            for i, col in enumerate(cols):
                if any(col):
                    xi = S.CTX.from_dict({mons[dl][j]: fmpq(x) for j, x in enumerate(col) if x})
                    sq += xi * xi
            R0 -= to_box(g * den) * sq * fmpq(1, 4 ** s)
            weights.append({"factors": list(facs), "gens": [ip for _, ip in gi], "deg": deg, "delta": dl, "s": s,
                            "cols": cols, "blocks": len(blks), "source_columns": sum(
                                len(b["matrix"]) if isinstance(b["matrix"], list) else len(b["matrix"]["red"]) for b in blks)})
        # the residual in the unit of the checker, and its Chebyshev coefficients
        Rint = {}
        for e, cf in (R0 * ((MT * fd) << K)).to_dict().items():
            assert cf.q == 1, "the residual is not an integer polynomial in the unit of the checker"
            Rint[tuple(int(x) for x in e)] = int(cf.p)
        N = cheb_int(Rint, D)
        slack = N.get((0, 0, 0), 0) - sum(abs(v) for k, v in N.items() if k != (0, 0, 0))
        c2 = slack >> D                                        # floor: the constant in the unit of the type
        N[(0, 0, 0)] = N.get((0, 0, 0), 0) - (c2 << D)
        cnew = fmpq(c2, (MT * fd) << K)
        e_new += count[tr] * cnew
        csrc = rat(var["c_%d_%d_%d" % tr][0])
        # for comparison: the bound from the coefficients in the monomials of the box
        mono = Rint.get((0, 0, 0), 0) - sum(abs(v) for k, v in Rint.items() if k != (0, 0, 0))
        loss_mono += count[tr] * (csrc - fmpq(mono, (MT * fd) << K))
        # the further inequalities that the source declares for the type: (family, integer polynomial)
        key = "%d,%d,%d" % tr
        dsc = cfg.get("cut_descriptors", {}).get(key, [])
        cuts = [((dsc[i] or {}).get("family") if i < len(dsc) else None, int_poly(poly(cut))[1])
                for i, cut in enumerate(cfg.get("extra_cuts", {}).get(key, []))]
        types.append({"type": tr, "triples": count[tr], "boxes": boxes, "shares": shares, "MT": MT, "weights": weights,
                      "cuts": cuts, "c2": c2, "cheb": N, "constant_loss": csrc - cnew, "Rint": Rint,
                      "coefficient_bits": max((abs(v).bit_length() for v in Rint.values()), default=0)})
        if log:
            log(f"  type {tr}: {len(weights)} weights, {sum(len(w['cols']) for w in weights)} columns "
                f"({sum(w['source_columns'] for w in weights)} in the source), constant loss "
                f"{float(Fr(int((csrc - cnew).p), int((csrc - cnew).q))):.3e}, elapsed {time.time() - t0:.1f} s")
    f = lambda x: float(Fr(int(x.p), int(x.q)))
    form = {"name": os.path.basename(path).replace("_residual_exact.json", "").replace("_exact.json", ""),
            "n": n, "D": D, "m": m, "bits": bits, "root_bits": root_bits, "k1": k1, "k2": k2, "slots": slots,
            "sF": sF, "sP": sP, "A0": A0, "K": K, "fd": fd, "Y": Y, "types": types,
            "diag": diag, "bound": e_new,
            "pair_bounds": {tuple(int(x) for x in key.split(",")): tuple(Fr(int(rat(y).p), int(rat(y).q)) for y in val)
                            for key, val in cfg["pair_bounds"].items()}}
    col = lambda t: sum(len(w["cols"]) for w in t["weights"])
    ent = lambda t: sum(len(c) for w in t["weights"] for c in w["cols"])
    rec = {"kind": "s3n9-box-form", "name": form["name"], "class_sizes": n, "D": D, "bits": bits, "root_bits": root_bits,
           "box_bits": m, "root_scale": sF, "share_scale": sP, "unit_bits": K, "triple_types": len(types),
           "bound_source": f(e_src), "margin_source": f(e_src - fmpq(35, 2)), "bound_normal_form": f(e_new),
           "margin_normal_form": f(e_new - fmpq(35, 2)), "loss": f(e_src - e_new), "valid": bool(e_new > fmpq(35, 2)),
           "loss_with_monomials": f(loss_mono), "valid_with_monomials": bool(e_src - loss_mono > fmpq(35, 2)),
           "weights": sum(len(t["weights"]) for t in types), "columns": sum(col(t) for t in types),
           "entries": sum(ent(t) for t in types),
           "zero_columns": sum(1 for t in types for w in t["weights"] for c in w["cols"] if not any(c)),
           "source_blocks": sum(w["blocks"] for t in types for w in t["weights"]),
           "source_columns": sum(w["source_columns"] for t in types for w in t["weights"]),
           "root_columns": sum(len(Ym[0]) if Ym and Ym[0] else 0 for Ym in Y.values()),
           "coefficient_bits": max(t["coefficient_bits"] for t in types),
           "chebyshev_terms": sum(len(t["cheb"]) for t in types),
           "source_bytes": os.path.getsize(path), "seconds": round(time.time() - t0, 1),
           "types": [{"type": list(t["type"]), "triples": t["triples"], "weights": len(t["weights"]), "columns": col(t),
                      "entries": ent(t), "constant_loss": f(t["constant_loss"])} for t in types]}
    return form, rec


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("certificate")
    ap.add_argument("--bits", type=int, default=32)
    ap.add_argument("--root-bits", type=int, default=44)
    ap.add_argument("--box-bits", type=int, default=8)
    a = ap.parse_args()
    form, r = convert(a.certificate, a.bits, a.root_bits, a.box_bits, log=lambda *x: print(*x, file=sys.stderr, flush=True))
    print(json.dumps(r, indent=1))
    print(f"{r['name']}: bits {r['bits']}/{r['root_bits']}, box {r['box_bits']}: {r['weights']} weights, {r['columns']} columns "
          f"({r['source_columns']} in the source), bound {r['bound_source']:.9f} -> {r['bound_normal_form']:.9f} "
          f"(loss {r['loss']:.3e}, margin {r['margin_normal_form']:.3e}); valid {r['valid']}; with monomials: loss "
          f"{r['loss_with_monomials']:.3e}, valid {r['valid_with_monomials']}; coefficients of {r['coefficient_bits']} bits; "
          f"{r['seconds']} s", file=sys.stderr)
