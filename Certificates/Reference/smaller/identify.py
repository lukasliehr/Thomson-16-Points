"""Refine the energy and identify the symmetry of the locally unique root.
Uses the strict convexity in reduction/PROOF.md §2 and integer intervals.
"""

from pathlib import Path
from itertools import product, combinations
from math import prod
from fractions import Fraction as Q
import sys, json

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "reduction"))
import local as L

if not __debug__:
    raise RuntimeError("Assertions required")
# Recreate all intervals at the new common scale. Never mix with L.P.
L.D = D = 10**140
P = L.points()
U = Q(
    "0.36818862454788703962126019619784314975592514977297739071011646574207505324061310572382109661036779459678"
)
V = Q(
    "-0.2674163554337054756130251343356106884460583187486552772843984453201734644018604908898628911079543126881"
)
sgn = [s for s in product((1, -1), repeat=3) if prod(s) == 1]
A = [L.unit(s) for s in sgn]
w = [1, U, V]
for i in range(3):
    A.extend(L.unit([x * y for x, y in zip(s, w)]) for s in sgn)
    w = [w[-1], *w[:-1]]
order = [6, 14, 0, 1, 3, 4, 10, 9, 13, 5, 8, 11, 15, 7, 2, 12]
assert sorted(order) == list(range(16))
Y = [A[i] for i in order]
for p, y in zip(P, Y):
    assert all((u - v).lt_abs(Q(1, 10**18)) for u, v in zip(p, y))
boxfile = (BASE.parent / "top30/cover/boxes.txt").read_text().splitlines()[-1].split()[0] + ".json"
bounds = json.loads((BASE.parent / "top30/cfg" / boxfile).read_text())["pair_bounds"]
deg = [0] * 16
gradient = [[L.interval(0) for _ in range(3)] for _ in range(16)]
energy = L.interval(0)
for i, j in L.pairs:
    t = L.dot(Y[i], Y[j])
    lo, hi = map(Q, bounds[f"{i},{j}"])
    assert min(t.lo - lo * D, hi * D - t.hi) > D // 10
    if lo == Q(3, 10):
        deg[i] += 1
        deg[j] += 1
    diff = [a - b for a, b in zip(Y[i], Y[j])]
    inv = L.dot(diff, diff).sqrt().inv()
    energy += inv
    for a in range(3):
        q = inv * inv * inv * diff[a]
        gradient[i][a] -= q
        gradient[j][a] += q
for g, y in zip(gradient, Y):
    n = L.dot(g, y)
    assert all((gi - n * yi).lt_abs(Q(1, 10**100)) for gi, yi in zip(g, y))
assert deg == [6 if i < 4 else 5 for i in order]
assert all(
    abs(abs(m.lo) - abs(n.lo)) - (m.hi - m.lo) - (n.hi - n.lo) > D // 12 for m, n in combinations(A[4], 2)
)
# Tangent gradient at Y < 7e-100, so slice gradient < 8e-100.
# The strict convexity bound gives energy loss <= (5/2)*(8e-100)^2.
lower = Q(energy.lo, D) - Q(160, 10**200)
upper = Q(energy.hi, D)
prefix = (
    "92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646"
)
assert len(prefix.split(".")[1]) == 100
ulp = Q(1, 10**100)
assert Q(prefix) < lower <= upper < Q(prefix) + ulp
print("PASS  degree-six axis set, distinct absolute coordinates, clearance > 0.1")
print("PASS  tangent gradient norm < 7e-100 and energy strictly within one last decimal unit above")
print(prefix)
