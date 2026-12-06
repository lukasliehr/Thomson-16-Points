"""Add products of the interval constraints to a cell with every point a class of its own (a strengthening of the
typed three-point bound on wide cells; floating point experiment, nothing here is a certificate).

    python addcuts.py IN.json OUT.json [pairs] [triples] [bp]

The bound of tb2.py uses, for a triple type with the three inner products (u, v, t) in a box, the multipliers
1, (u - lo), (hi - u), ... (one interval constraint at a time) and the Gram determinant.  This adds
  bp       (u - lo)(hi - u) for each of the three variables                      (key box_products of tb2.py)
  pairs    (constraint of one variable) x (constraint of another): 12 products    (key extra_cuts)
  triples  one constraint of each variable: 8 products                            (key extra_cuts)
each with a sum of squares of the degree that the degree D of the cell allows.  The family is closed under every
relabelling that preserves the intervals, so tbsym.py may still reduce by the symmetry group of the cell.
"""
import itertools
import json
import sys
from fractions import Fraction as F

cfg = json.load(open(sys.argv[1]))
opts = set(sys.argv[3:])
assert all(s == 1 for s in cfg["class_sizes"]), "every point a class of its own"
C = len(cfg["class_sizes"])
B = {tuple(sorted(map(int, k.split(",")))): (F(v[0]), F(v[1])) for k, v in cfg["pair_bounds"].items()}


def lin(var, side, J):
    """The polynomial (x_var - lo) or (hi - x_var) as {exponent: coefficient}."""
    lo, hi = J[var]
    e = tuple(1 if q == var else 0 for q in range(3))
    return {e: F(1), (0, 0, 0): -lo} if side == 0 else {e: F(-1), (0, 0, 0): hi}


def mul(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            out[e] = out.get(e, F(0)) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


cuts = {}
for tr in itertools.combinations(range(C), 3):
    a, b, c = tr
    J = [B[(a, b)], B[(a, c)], B[(b, c)]]
    L = []
    if "pairs" in opts:
        for i, j in ((0, 1), (0, 2), (1, 2)):
            for si in (0, 1):
                for sj in (0, 1):
                    L.append(mul(lin(i, si, J), lin(j, sj, J)))
    if "triples" in opts:
        for s in itertools.product((0, 1), repeat=3):
            L.append(mul(mul(lin(0, s[0], J), lin(1, s[1], J)), lin(2, s[2], J)))
    if L:
        cuts[f"{a},{b},{c}"] = [{",".join(map(str, e)): str(cf) for e, cf in p.items()} for p in L]
if cuts:
    cfg["extra_cuts"] = cuts
if "bp" in opts:
    cfg["box_products"] = True
cfg["name"] = cfg.get("name", "cell") + "+" + "+".join(sorted(opts))
json.dump(cfg, open(sys.argv[2], "w"))
print(sys.argv[2], "cuts per triple:", len(next(iter(cuts.values()))) if cuts else 0, "box products:", "bp" in opts)
