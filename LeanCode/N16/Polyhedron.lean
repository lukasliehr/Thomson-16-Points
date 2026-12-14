module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Thomson problem for 16 points: the polyhedron of the minimizer (statements)

This file contains a table and statements and nothing else. The statements describe the convex hull of a
configuration `x` of sixteen points of `ℝ³`.

**The candidate** (`Xdec`). The minimizer of the Coulomb energy of sixteen points on the unit sphere of `ℝ³` consists
of the four vertices of a regular tetrahedron and of the twelve images of one further point under the rotations of
the tetrahedron. `Xdec` is this configuration with decimal coordinates of fifteen places, in the labels of the
statement of `Showcase.lean`: the points `0, …, 3` are the vertices `(±1, ±1, ±1)/√3` with an even number of minus
signs, and the point `4 + 4 k + s` arises from the point `(a, b, c)` of the theorem by the cyclic permutation of the
coordinates by `k` places and the `s`-th change of the signs.

**Faces** (`IsFace`). A set `S` of labels is a *face* of `x` if there is a plane `⟨u, p⟩ = c` with `u ≠ 0` such that
all points of `x` lie in the half-space `⟨u, p⟩ ≤ c` and the points of `x` in the plane are exactly those with a label
in `S`, and if `S` is not empty. The faces of `x` in this sense are the vertex sets of the proper faces of the convex
hull of `x`: the intersections of the convex hull with its supporting planes.

**The polyhedron** (`Polyhedron`). The faces of `x` are the sixteen single points, the 42 pairs of `polyEdges` and
the 28 triples of `polyTriangles`, and no other sets. So the convex hull of `x` is a polyhedron whose vertices are
the sixteen points, with 42 edges and 28 faces, all of which are triangles.

**The inner products** (`EdgeAngles`). The inner products of the two points of an edge lie in `[0.472, 0.657]`, and
those of the other pairs of points are at most `0.002`. For points of the unit sphere these are angular distances
between `48.9°` and `61.9°` for the edges and of more than `89.8°` for the other pairs.

The theorems `N16.Analytic.polyhedron_of_close` and `N16.Analytic.edgeAngles_of_close` of
`N16/Analytic/Polyhedron.lean` prove both statements for every configuration whose coordinates differ from those of
the candidate `Xdec` by at most `10⁻¹⁰`, hence for the minimizer of `N16.Thomson16Structure`.
-/

@[expose] public section

namespace N16

open Finset

/-- The coordinates of the candidate in units of `10⁻¹⁵`. -/
def XdecZ : Fin 16 → Fin 3 → ℤ :=
  ![![577350269189626, 577350269189626, 577350269189626],
    ![577350269189626, -577350269189626, -577350269189626],
    ![-577350269189626, 577350269189626, -577350269189626],
    ![-577350269189626, -577350269189626, 577350269189626],
    ![910191940521804, 335122318655295, -243400211479473],
    ![910191940521804, -335122318655295, 243400211479473],
    ![-910191940521804, 335122318655295, 243400211479473],
    ![-910191940521804, -335122318655295, -243400211479473],
    ![335122318655295, -243400211479473, 910191940521804],
    ![335122318655295, 243400211479473, -910191940521804],
    ![-335122318655295, -243400211479473, -910191940521804],
    ![-335122318655295, 243400211479473, 910191940521804],
    ![-243400211479473, 910191940521804, 335122318655295],
    ![-243400211479473, -910191940521804, -335122318655295],
    ![243400211479473, 910191940521804, -335122318655295],
    ![243400211479473, -910191940521804, 335122318655295]]

/-- **The candidate**, with decimal coordinates of fifteen places. -/
noncomputable def Xdec (i : Fin 16) (k : Fin 3) : ℝ := (XdecZ i k : ℝ) / 10 ^ 15

/-- The 42 edges of the polyhedron: pairs `i < j` of labels. -/
def polyEdges : List (Fin 16 × Fin 16) :=
  [(0, 4), (0, 5), (0, 8), (0, 11), (0, 12), (0, 14), (1, 4), (1, 5), (1, 9), (1, 10), (1, 13), (1, 15), (2, 6),
   (2, 7), (2, 9), (2, 10), (2, 12), (2, 14), (3, 6), (3, 7), (3, 8), (3, 11), (3, 13), (3, 15), (4, 5), (4, 9),
   (4, 14), (5, 8), (5, 15), (6, 7), (6, 11), (6, 12), (7, 10), (7, 13), (8, 11), (8, 15), (9, 10), (9, 14),
   (10, 13), (11, 12), (12, 14), (13, 15)]

/-- The 28 triangular faces of the polyhedron: triples `i < j < k` of labels. -/
def polyTriangles : List (Fin 16 × Fin 16 × Fin 16) :=
  [(0, 4, 5), (0, 4, 14), (0, 5, 8), (0, 8, 11), (0, 11, 12), (0, 12, 14), (1, 4, 5), (1, 4, 9), (1, 5, 15),
   (1, 9, 10), (1, 10, 13), (1, 13, 15), (2, 6, 7), (2, 6, 12), (2, 7, 10), (2, 9, 10), (2, 9, 14), (2, 12, 14),
   (3, 6, 7), (3, 6, 11), (3, 7, 13), (3, 8, 11), (3, 8, 15), (3, 13, 15), (4, 9, 14), (5, 8, 15), (6, 11, 12),
   (7, 10, 13)]

/-- The points of `x` with a label in `S` form a face of the convex hull of `x`: a plane `⟨u, p⟩ = c` has all points
of `x` on one side, and it contains the points with a label in `S` and no other point of `x`. -/
def IsFace (x : Fin 16 → Fin 3 → ℝ) (S : Set (Fin 16)) : Prop :=
  S.Nonempty ∧ ∃ (u : Fin 3 → ℝ) (c : ℝ), u ≠ 0 ∧ ∀ i, ∑ k, u k * x i k ≤ c ∧ (∑ k, u k * x i k = c ↔ i ∈ S)

/-- **The polyhedron**: the faces of `x` are its sixteen points, the 42 pairs of `polyEdges` and the 28 triples of
`polyTriangles`. -/
def Polyhedron (x : Fin 16 → Fin 3 → ℝ) : Prop :=
  ∀ S : Set (Fin 16), IsFace x S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ polyEdges ∧ S = {i, j}) ∨ (∃ i j k, (i, j, k) ∈ polyTriangles ∧ S = {i, j, k})

/-- **The inner products of the pairs of points**: at least `0.472` and at most `0.657` for the two points of an
edge, at most `0.002` for every other pair. -/
def EdgeAngles (x : Fin 16 → Fin 3 → ℝ) : Prop :=
  ∀ i j : Fin 16, i < j →
    ((i, j) ∈ polyEdges → (472 : ℝ) / 1000 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 657 / 1000)
      ∧ ((i, j) ∉ polyEdges → ∑ k, x i k * x j k ≤ 2 / 1000)

end N16
