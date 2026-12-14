import Mathlib
import Certificates.Theorem.Thomson16

/-!
# The Thomson problem for 16 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 16`: the minimizer consists of the four vertices of a
regular tetrahedron and of the twelve images of one further point under the rotations of the
tetrahedron, it is unique up to orthogonal transformations and relabelling of the points, its
symmetry group is the rotation group `T` of the tetrahedron, and its convex hull is a polyhedron
with 42 edges and 28 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson16

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Sixteen distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 16 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 120 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 16 → Point) : ℝ :=
  ∑ i : Fin 16, ∑ j : Fin 16 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 16)` is the type of the permutations of the
labels `0, …, 15`. -/
def Congruent (Y Z : Fin 16 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 16 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## A tetrahedron and an orbit of its rotations -/

/-- `X(a, b, c)` consists of the four points `(±1, ±1, ±1)/√3` with an even number of minus signs,
which are the vertices of a regular tetrahedron, and of the twelve points that arise from
`(a, b, c)` by the cyclic permutations of the coordinates and by changes of the signs of two
coordinates. These twelve points are the images of `(a, b, c)` under the twelve rotations of the
tetrahedron. Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x, y, z)`, and
`![x₀, …, x₁₅]` is the family with the entries `x₀, …, x₁₅`. -/
def X (a b c : ℝ) : Fin 16 → Point :=
  let d : ℝ := 1 / √3
  ![!₂[ d,  d,  d], !₂[ d, -d, -d], !₂[-d,  d, -d], !₂[-d, -d,  d],
    !₂[ a,  b,  c], !₂[ a, -b, -c], !₂[-a,  b, -c], !₂[-a, -b,  c],
    !₂[ b,  c,  a], !₂[ b, -c, -a], !₂[-b,  c, -a], !₂[-b, -c,  a],
    !₂[ c,  a,  b], !₂[ c, -a, -b], !₂[-c,  a, -b], !₂[-c, -a,  b]]

/-! ## The symmetry group -/

/-- The four changes of signs with an even number of minus signs. -/
def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The twelve rotations of the tetrahedron with the vertices `(±1, ±1, ±1)/√3`: the map
`rotation s k` permutes the coordinates of a point cyclically by `k` places and then changes
their signs by `signs s`. It maps `(p₀, p₁, p₂)` to `(± p_k, ± p_{k+1}, ± p_{k+2})`, where the
indices are taken modulo `3`. For `s = 0` and `k = 0` it is the identity; the other eleven maps
are the rotations by `π` about the three coordinate axes and the rotations by `2π/3` and `4π/3`
about the four axes through the vertices of the tetrahedron. -/
def rotation (s : Fin 4) (k : Fin 3) (p : Point) : Point :=
  !₂[signs s 0 * p k, signs s 1 * p (k + 1), signs s 2 * p (k + 2)]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 15}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 16 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the rotation group `T` of the tetrahedron: the twelve rotations
`rotation s k` are symmetries of `Z`, and every orthogonal transformation that is a symmetry of
`Z` is one of them. In particular no reflection is a symmetry of `Z`. Here `⇑U` is the orthogonal
transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupT (Z : Fin 16 → Point) : Prop :=
  (∀ s k, IsSymmetry (rotation s k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ s k, ⇑U = rotation s k

/-! ## The polyhedron -/

/-- The 42 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 16 × Fin 16) :=
  [(0, 4), (0, 5), (0, 8), (0, 11), (0, 12), (0, 14), (1, 4), (1, 5), (1, 9), (1, 10), (1, 13),
   (1, 15), (2, 6), (2, 7), (2, 9), (2, 10), (2, 12), (2, 14), (3, 6), (3, 7), (3, 8), (3, 11),
   (3, 13), (3, 15), (4, 5), (4, 9), (4, 14), (5, 8), (5, 15), (6, 7), (6, 11), (6, 12), (7, 10),
   (7, 13), (8, 11), (8, 15), (9, 10), (9, 14), (10, 13), (11, 12), (12, 14), (13, 15)]

/-- The 28 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 16 × Fin 16 × Fin 16) :=
  [(0, 4, 5), (0, 4, 14), (0, 5, 8), (0, 8, 11), (0, 11, 12), (0, 12, 14), (1, 4, 5), (1, 4, 9),
   (1, 5, 15), (1, 9, 10), (1, 10, 13), (1, 13, 15), (2, 6, 7), (2, 6, 12), (2, 7, 10),
   (2, 9, 10), (2, 9, 14), (2, 12, 14), (3, 6, 7), (3, 6, 11), (3, 7, 13), (3, 8, 11),
   (3, 8, 15), (3, 13, 15), (4, 9, 14), (5, 8, 15), (6, 11, 12), (7, 10, 13)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 16 → Point) (S : Set (Fin 16)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 16 vertices `Z 0, …, Z 15`, the 42 edges of the
list `edges` and the 28 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 16 → Point) : Prop :=
  ∀ S : Set (Fin 16), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 55 decimal places, which approximates the first coordinate of the point
`(a, b, c)` of the theorem. -/
def a₀ : ℝ := 0.9101919405218037578587366882032669187116964727686073997

/-- A decimal number with 55 decimal places, which approximates the second coordinate. -/
def b₀ : ℝ := 0.3351223186552951353836586469864454887616801520353919960

/-- A decimal number with 55 decimal places, which approximates the third coordinate. -/
def c₀ : ℝ := -0.2434002114794727874150371533325664391107198784059922310

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646

/-! ## Translation to the definitions of the proof

The proof in `LeanCode` states the theorem for the family `N16.orbit`, with the rotations
`N16.Symmetry.act` and with a configuration given by its coordinates `Fin 16 → Fin 3 → ℝ` in the
statement on the polyhedron. The lemmas of this section translate its statements to the
definitions above. -/

/-- The two forms of the coordinate of the vertices of the tetrahedron. -/
private theorem one_div_sqrt_three : (1 : ℝ) / √3 = √(1 / 3) := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- The family `X(a, b, c)` is the family of the proof. -/
private theorem X_eq (a b c : ℝ) : X a b c = N16.orbit a b c := by
  unfold X
  rw [one_div_sqrt_three]
  funext i
  fin_cases i <;> rfl

/-- The twelve rotations are the rotations of the proof. -/
private theorem rotation_eq (s : Fin 4) (k : Fin 3) : rotation s k = N16.Symmetry.act s k := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i <;> fin_cases k <;> rfl

/-- A face in the coordinates of the proof. -/
private theorem isFace_toE (x : Fin 16 → Fin 3 → ℝ) (S : Set (Fin 16)) :
    IsFace (N16.Analytic.toE x) S ↔ N16.IsFace x S := by
  have key : ∀ (u : Point) (i : Fin 16), inner ℝ u (N16.Analytic.toE x i) = ∑ k, u k * x i k := by
    intro u i
    simp [N16.Analytic.toE, PiLp.inner_apply, mul_comm]
  constructor
  · rintro ⟨hne, u, c, hu, h⟩
    refine ⟨hne, u.ofLp, c, fun h0 => hu ?_, fun i => ?_⟩
    · exact WithLp.ofLp_injective 2 h0
    · rw [← key u i]
      exact h i
  · rintro ⟨hne, u, c, hu, h⟩
    refine ⟨hne, WithLp.toLp 2 u, c, fun h0 => hu ?_, fun i => ?_⟩
    · exact WithLp.toLp_injective 2 h0
    · rw [key]
      exact h i

/-- **The Thomson problem for 16 points.** There are real numbers `a`, `b`, `c` with the following
properties.

* `a`, `b`, `c` agree with the decimal numbers `a₀`, `b₀`, `c₀` up to `10⁻⁵⁵`.
* `X(a, b, c)` is a configuration of 16 distinct points on the unit sphere, every such
  configuration `Y` satisfies `E(X(a, b, c)) ≤ E(Y)`, and equality holds exactly when `Y` arises
  from `X(a, b, c)` by an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(a, b, c)` is the rotation group `T` of the tetrahedron: the twelve
  rotations `rotation s k` map the set of the points of `X(a, b, c)` onto itself, and they are the
  only orthogonal transformations with this property.
* The convex hull of `X(a, b, c)` is a polyhedron with 16 vertices, 42 edges and 28 triangular
  faces: a plane that has all points of `X(a, b, c)` on one side and contains one of them contains
  exactly one of them, or the two points of one of the 42 edges, or the three points of one of the
  28 triangles, and each of these sets occurs.
* The minimal energy `E(X(a, b, c))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the
  digits of `E₀` are its first 100 decimal places.

Every minimizer arises from `X(a, b, c)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(a, b, c)` by the
same orthogonal transformation. -/
theorem thomson_16_points :
    ∃ a b c : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 55 ∧ |b - b₀| ≤ 1 / 10 ^ 55 ∧ |c - c₀| ≤ 1 / 10 ^ 55 ∧
      IsUniqueMinimizer (X a b c) ∧
      HasSymmetryGroupT (X a b c) ∧
      IsPolyhedron (X a b c) ∧
      E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10 ^ 100 := by
  -- The theorem in the form of the proof (`Certificates/Theorem/Thomson16.lean`), for the family
  -- `N16.orbit`.
  obtain ⟨a, b, c, ⟨ha, hb, hc⟩, hmin, heq, hsym, hpoly, hlo, hhi⟩ : N16.Thomson16Structure :=
    N16.thomson16Structure
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  rw [X_eq]
  refine ⟨⟨hmin.1, fun Y hY => ⟨hmin.2 Y hY, heq Y hY⟩⟩, ⟨fun s k => ?_, fun U hU => ?_⟩,
    fun S => ?_, ?_, ?_⟩
  · -- the twelve rotations are symmetries
    rw [rotation_eq]
    exact hsym.1 s k
  · -- no further symmetry
    obtain ⟨s, k, h⟩ := hsym.2 U hU
    exact ⟨s, k, by rw [rotation_eq]; exact h⟩
  · -- the polyhedron
    rw [show N16.orbit a b c = N16.Analytic.toE (N16.orbitRows (√(1 / 3)) a b c) from rfl,
      isFace_toE]
    exact hpoly S
  · -- the lower bound of the minimal energy
    have e : E₀ = N16.Precision.endpoint := by norm_num [E₀, N16.Precision.endpoint]
    rw [e]
    exact hlo
  · -- the upper bound of the minimal energy
    have e : E₀ + 1 / 10 ^ 100 = N16.Precision.ceiling := by
      norm_num [E₀, N16.Precision.ceiling]
    rw [e]
    exact hhi

end Thomson16

/-- info: 'Thomson16.thomson_16_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson16.thomson_16_points
