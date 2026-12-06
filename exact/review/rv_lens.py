#!/usr/bin/env python3
"""Reviewer's side computation for observation A of REVIEW.md (floating point, a grid; an illustration, not a proof).

Points 1 and 3 of the cell ext8-002 have inner product t13 in [2/5, 19/25].  A point p with inner products in [2/5, 19/25]
with both of them lies in a region A(t13) that has two components (mirror images in the plane of 1, 3 and the centre).
Printed: for a grid of t13, the least inner product of two points of the same component (grid of 60 x 60 points per
component, all pairs).  If it stays above 2/5, three points that are pairwise at most 2/5 (the points 0, 7, 8 of the cell)
cannot all lie in A: two of them would share a component.
"""
import math

lo, hi = 0.4, 0.76
worst = 1.0
for step in range(0, 41):
    t13 = lo + (hi - lo) * step / 40
    a = 0.5 * math.acos(t13)                             # the points 1, 3 are (+-sin a, 0, cos a)
    sa, ca = math.sin(a), math.cos(a)
    pts = []
    n = 60
    for i in range(n + 1):
        for j in range(n + 1):
            p1 = lo + (hi - lo) * i / n                  # inner product with the point 1
            p3 = lo + (hi - lo) * j / n                  # inner product with the point 3
            x = (p1 - p3) / (2 * sa)
            z = (p1 + p3) / (2 * ca)
            y2 = 1 - x * x - z * z
            if y2 > 0:
                pts.append((x, math.sqrt(y2), z))
    m = 1.0
    for p in pts:
        for q in pts:
            d = p[0] * q[0] + p[1] * q[1] + p[2] * q[2]
            if d < m:
                m = d
    worst = min(worst, m)
    if step % 5 == 0:
        print(f"t13 = {t13:.3f}: component has {len(pts)} grid points (of {(n + 1) ** 2}); least inner product of two points of one component {m:.4f}")
print(f"least value over the grid of t13: {worst:.4f}  ({'above' if worst > lo else 'NOT above'} 2/5)")
