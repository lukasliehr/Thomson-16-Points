"""Floating-point side of the exact certificates of N16/exact: from a solution of the model of tby.py to a file of the
format "N16-typed-cert-1" that check16.py verifies.  Nothing here is trusted: whatever this module writes, the checker
computes the bound that the written numbers prove.

The intermediate object ("float certificate", a dictionary) holds, in floating point, exactly the data of the format:

  name, N, sizes
  pairs[(a, b)]   lo, hi (Fractions), extra (list of Fractions, monomials in t), shares {c: Chebyshev coefficients},
                  minor {"lo": Y, "hi": Y}            factors of the two sums of squares of the minorant identity
  roots[(a, k)]   feats (list of ("g", 0) or (b, i)), Y   rooted block F = Y Y^T in the features T_i(box coordinate)
  zonal[n]        V                                    C^(n) = V V^T (rows: classes)
  triples[t]      list of (weight, degree, Y)          sums of squares in the basis T_i(x) T_j(y) T_k(z)

Relation to the model (tb2.Model / tby.ModelY), which is a matter of scalings only:
  rooted features of the model are T_i / fscale;  the weight "det" of the model is det / scale;  the two-point block of the
  model is Ct[a, b] = sqrt(n_a n_b) C[a, b].
"""
import gzip
import json
import math
import time
from fractions import Fraction as Fr

import numpy as np

FORMAT = "N16-typed-cert-1"
S2 = math.sqrt(2.0)


# ---------------------------------------------------------------------------------------------- small tools
def tri_index(n):
    """Rows and columns of the scaled upper triangle in the order of tb2.py (column-major)."""
    iu, ju = np.triu_indices(n)
    order = np.lexsort((iu, ju))
    return iu[order], ju[order]


def svec(M):
    n = M.shape[0]
    iu, ju = tri_index(n)
    v = ((M + M.T) / 2)[iu, ju].copy()
    v[iu != ju] *= S2
    return v


def unsvec_batch(R, n):
    """Rows of R (m, n(n+1)/2) as symmetric matrices (m, n, n)."""
    iu, ju = tri_index(n)
    val = np.array(R, float)
    val[:, iu != ju] /= S2
    M = np.zeros((R.shape[0], n, n))
    M[:, iu, ju] = val
    M[:, ju, iu] = val
    return M


def psd_factor(G, drop=0.0):
    """Y with Y Y^T equal to the part of the symmetric matrix G on its eigenvalues above drop * (largest eigenvalue)."""
    w, V = np.linalg.eigh((G + G.T) / 2)
    keep = w > max(float(w.max()), 0.0) * drop
    keep &= w > 0.0
    return V[:, keep] * np.sqrt(w[keep])


def isqrt_frac(x, bits, up):
    """A dyadic rational with `bits` binary places below (up = False) or above (up = True) the square root of x >= 0."""
    num = x.numerator * 4 ** bits
    r = math.isqrt(num // x.denominator)
    if up and Fr(r * r) * x.denominator < num:
        r += 1
    while not up and Fr(r * r) * x.denominator > num:           # cannot happen; kept for clarity
        r -= 1
    return Fr(r, 2 ** bits)


def exact_extra(cfg, key, tau_bits=40):
    """The polynomial added to the potential of a pair type as exact rationals (monomials in t).  A polynomial of the form
    -c (t - t0)^2 (penalized cells of mk16.py / mkinv16.py) is replaced by -c (t - tau)^2 with c the nearest fraction with
    denominator at most 10^6 and tau the nearest multiple of 2^-tau_bits; anything else is taken as the exact value of the
    floating-point numbers."""
    pol = cfg.get("pair_extra", {}).get(key)
    if pol is None:
        return [], None
    pol = [float(Fr(str(c))) if isinstance(c, str) else float(c) for c in pol]
    if len(pol) == 3 and pol[2] < 0 and abs(pol[0] + pol[1] ** 2 / (4 * -pol[2])) <= 1e-12 * max(1.0, abs(pol[0])):
        c = Fr(-pol[2]).limit_denominator(10 ** 6)
        t0 = Fr(pol[1]) / (2 * Fr(-pol[2]))
        tau = Fr(round(t0 * 2 ** tau_bits), 2 ** tau_bits)
        return [-c * tau * tau, 2 * c * tau, -c], (c, tau)
    return [Fr(c) for c in pol], None


# ---------------------------------------------------------------------------------------------- from the model
def model_blocks(m):
    """For every PSD block of the model: what it is in the format, and the scaling of its rows.
    Returns a list of (block of the model, kind, key, row scale or None)."""
    out = []
    for blk in m.psd:
        kind = blk.get("kind")
        if kind == "root":
            a, k = blk["root"], blk["k"]
            sc = np.array([1.0 if bb == "g" else 1.0 / m.fscale(a, bb, k) for bb, i in blk["feats"]])
            out.append((blk, "root", (a, k), sc))
        elif kind == "gram":
            w = blk["weight"]
            if w == "det":
                info = [bl for bl in m.tinfo[blk["tr"]]["blocks"] if bl["kind"] == "det"][0]
                sc = np.full(blk["n"], 1.0 / math.sqrt(info["scale"]))
            elif w == "one" or (w[:2] in ("lo", "hi") and w[2:] in ("0", "1", "2")):
                sc = None
            else:
                raise SystemExit(f"the weight {w} of the model is not part of the certificate format")
            out.append((blk, "gram", (blk["tr"], w, blk["deg"]), sc))
        elif kind == "minor":
            out.append((blk, "minor", (blk["edge"], "lo" if blk["sign"] > 0 else "hi"), None))
        elif kind == "zonal":
            sc = np.array([1.0 / math.sqrt(n) for n in m.sizes])
            out.append((blk, "zonal", blk["deg"], sc))
        else:
            raise SystemExit(f"a block of kind {kind} of the model is not part of the certificate format")
    return out


def shares_of(m, vfree):
    """All shares of the model with their D + 1 Chebyshev coefficients (the constant is 0 where the model has none)."""
    out = {}
    for (a, b) in m.edges:
        for c, mc in m.avail(a, b):
            cols = m.share_cols(a, b, c)
            out[(a, b, c)] = np.array([vfree[j] if j >= 0 else 0.0 for j in cols])
    return out


def floatcert(m, cfg, shares, factors, tau_bits=40, sbits=60):
    """The float certificate from the shares {(a, b, c): coefficients} and the factors {name of a block of the model: Y}
    (Y Y^T = the matrix of the block in the model's own scaling)."""
    fc = dict(name=cfg.get("name"), N=m.N, sizes=list(m.sizes), pairs={}, roots={}, zonal={}, triples={})
    pen = None
    for (a, b) in m.edges:
        lo, hi = (Fr(x) for x in cfg["pair_bounds"].get(f"{a},{b}", cfg["pair_bounds"].get(f"{b},{a}")))
        extra, pe = exact_extra(cfg, f"{a},{b}" if f"{a},{b}" in cfg.get("pair_extra", {}) else f"{b},{a}", tau_bits)
        pen = pen or pe
        fc["pairs"][(a, b)] = dict(lo=lo, hi=hi, extra=extra, s0=isqrt_frac(2 - 2 * hi, sbits, False), s1=isqrt_frac(2 - 2 * lo, sbits, True),
                                   shares={}, minor={})
    for (a, b, c), v in shares.items():
        fc["pairs"][(a, b)]["shares"][c] = np.array(v, float)
    for blk, kind, key, sc in model_blocks(m):
        Y = factors.get(blk["name"])
        if Y is None or Y.shape[1] == 0:
            continue
        Y = Y if sc is None else Y * sc[:, None]
        if kind == "root":
            fc["roots"][key] = dict(feats=list(blk["feats"]), Y=Y)
        elif kind == "gram":
            tr, w, deg = key
            fc["triples"].setdefault(tuple(tr), []).append((w, deg, Y))
        elif kind == "minor":
            fc["pairs"][tuple(key[0])]["minor"][key[1]] = Y
        elif kind == "zonal":
            fc["zonal"][key] = Y
    fc["penalty"] = None if pen is None else str(pen[0])
    return fc


def factors_from_solution(m, vpsd, drop=0.0):
    mats = m.mats(vpsd)
    return {name: psd_factor(M, drop) for name, M in mats.items()}


# ---------------------------------------------------------------------------------------------- writing
def dyadic(M, bits):
    """{"e": bits, "m": rows of integers}: every entry rounded to the nearest multiple of 2^-bits (exactly)."""
    A = np.rint(np.asarray(M, float) * 2.0 ** bits)
    return {"e": int(bits), "m": [[int(v) for v in row] for row in A]}


def write_cert(fc, path, bits=60, provenance=None):
    """Write the float certificate as a file of the format (gzip if the name ends with .gz).  Returns the number of integers."""
    count = 0
    pairs = []
    for (a, b), pr in sorted(fc["pairs"].items()):
        rec = {"a": a, "b": b, "lo": str(pr["lo"]), "hi": str(pr["hi"]), "s0": str(pr["s0"]), "s1": str(pr["s1"])}
        if pr["extra"]:
            rec["extra"] = [str(x) for x in pr["extra"]]
        rec["shares"] = {}
        for c, v in sorted(pr["shares"].items()):
            d = dyadic([v], bits)
            rec["shares"][str(c)] = {"e": d["e"], "c": d["m"][0]}
            count += len(v)
        rec["minor"] = {}
        for key, Y in pr["minor"].items():
            rec["minor"][key] = dyadic(Y, bits)
            count += Y.size
        pairs.append(rec)
    roots = []
    for (a, k), blk in sorted(fc["roots"].items()):
        roots.append({"a": a, "k": k, "feats": [["g"] if bb == "g" else [int(bb), int(i)] for bb, i in blk["feats"]],
                      "Y": dyadic(blk["Y"], bits)})
        count += blk["Y"].size
    zonal = []
    for n, V in sorted(fc["zonal"].items()):
        zonal.append({"n": int(n), "V": dyadic(V, bits)})
        count += V.size
    triples = []
    for t, blocks in sorted(fc["triples"].items()):
        triples.append({"t": list(map(int, t)), "blocks": [{"w": w, "deg": int(deg), "U": dyadic(Y, bits)} for (w, deg, Y) in blocks]})
        count += sum(Y.size for (_, _, Y) in blocks)
    obj = {"format": FORMAT, "name": fc["name"], "N": int(fc["N"]), "class_sizes": [int(x) for x in fc["sizes"]],
           "pairs": pairs, "roots": roots, "zonal": zonal, "triples": triples,
           "provenance": dict(provenance or {}, written_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), bits=int(bits),
                              integers=int(count))}
    data = json.dumps(obj, separators=(",", ":")).encode()
    if str(path).endswith(".gz"):
        with gzip.GzipFile(path, "wb", compresslevel=6, mtime=0) as fh:
            fh.write(data)
    else:
        with open(path, "wb") as fh:
            fh.write(data)
    return count
