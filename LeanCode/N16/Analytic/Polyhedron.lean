module

public import N16.Polyhedron
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

/-!
# The theorem for 16 points: the polyhedron of the minimizer

Let `x` be a configuration of sixteen points of `ℝ³` whose coordinates differ from those of the candidate `Xdec` by
at most `10⁻¹⁰`. This file proves that the convex hull of `x` is a polyhedron with 42 edges and 28 triangular faces
(`polyhedron_of_close : N16.Polyhedron x`) and the bounds for the inner products of its pairs of points
(`edgeAngles_of_close : N16.EdgeAngles x`). No certificate is used: every numerical fact is a statement about the
table `XdecZ` of the candidate, which the kernel decides in integers.

**Orientations.** `orient x i j k l` is the determinant of the vectors from the point `i` to the points `j`, `k`,
`l`: six times the oriented volume of the tetrahedron. For the table it is an integer in units of `10⁻⁴⁵`
(`orientZ`), and for `x` it differs from that of the table by at most `10⁻⁷` (`orient_close`). Every determinant that
the proof uses is at least `1/10` in absolute value for the table, so that it has the same sign for `x`
(`orient_pos`, `orient_neg`).

**The triangles are faces** (`tri_face`). For each of the 28 triples the other thirteen points lie strictly on one
side of the plane through its three points (`tri_side`). The normal of this plane is the functional of the face.

**Edges and vertices are faces.** The points common to two faces form a face (`isFace_inter`, with the sum of the two
functionals). Every pair of `polyEdges` is the intersection of two of the triangles, and so is every single point
(`edge_faces`, `vertex_faces`).

**There are no other faces** (`face_classify`). Let `S` be a face with the functional `u`.
* If `i < j` are in `S`, then `(i, j)` is an edge. Otherwise a certificate names three points `a, b, c` such that
  the vector from `i` to `j` is a combination of the vectors from `i` to `a`, `b`, `c` with positive coefficients
  (`nonEdgeCert`; the coefficients are quotients of four positive determinants, by Cramer's rule). The functional
  `u` is at most `0` on the three vectors and vanishes on their combination, so that it vanishes on all three, which
  span the space: `u = 0`.
* If `i < j < k` are in `S`, then `u` is a multiple of the normal of the plane through the three points
  (`triple_sign`), so that all points lie on one side of this plane. A triple that is not one of the 28 triangles
  has points strictly on both sides (`nonface_witness`). So the triple is a triangle, and a further point of `S`
  would lie in its plane, which contains no fourth point.
Hence `S` has one point, or the two points of an edge, or the three points of a triangle.
-/

@[expose] public section

namespace N16.Analytic

open Finset

/-! ## Determinants and inner products in coordinates -/

/-- The determinant of three vectors of `ℝ³`. -/
noncomputable def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

/-- The inner product of two vectors of `ℝ³`. -/
noncomputable def dotv (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The vector product of two vectors of `ℝ³`. -/
noncomputable def crossv (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem crossv_0 (a b : Fin 3 → ℝ) : crossv a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem crossv_1 (a b : Fin 3 → ℝ) : crossv a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem crossv_2 (a b : Fin 3 → ℝ) : crossv a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem sum_eq_dotv (u v : Fin 3 → ℝ) : ∑ k, u k * v k = dotv u v := by
  rw [Fin.sum_univ_three]
  rfl

/-- The triple product. -/
theorem dotv_crossv (a b c : Fin 3 → ℝ) : dotv (crossv a b) c = det3 a b c := by
  simp only [dotv, crossv_0, crossv_1, crossv_2, det3]
  ring

/-- Cramer's rule, paired with a vector `u`: the vector `v` in terms of `a`, `b`, `c`. -/
theorem cramer_dot (u v a b c : Fin 3 → ℝ) :
    det3 a b c * dotv u v = det3 v b c * dotv u a + det3 a v c * dotv u b + det3 a b v * dotv u c := by
  simp only [dotv, det3]
  ring

/-- A vector that is orthogonal to three vectors with a determinant other than `0` vanishes. -/
theorem eq_zero_of_dotv {u a b c : Fin 3 → ℝ} (hD : det3 a b c ≠ 0) (ha : dotv u a = 0) (hb : dotv u b = 0)
    (hc : dotv u c = 0) : u = 0 := by
  have e0 : det3 a b c * u 0 = (b 1 * c 2 - b 2 * c 1) * dotv u a + (c 1 * a 2 - c 2 * a 1) * dotv u b
      + (a 1 * b 2 - a 2 * b 1) * dotv u c := by
    simp only [dotv, det3]
    ring
  have e1 : det3 a b c * u 1 = (b 2 * c 0 - b 0 * c 2) * dotv u a + (c 2 * a 0 - c 0 * a 2) * dotv u b
      + (a 2 * b 0 - a 0 * b 2) * dotv u c := by
    simp only [dotv, det3]
    ring
  have e2 : det3 a b c * u 2 = (b 0 * c 1 - b 1 * c 0) * dotv u a + (c 0 * a 1 - c 1 * a 0) * dotv u b
      + (a 0 * b 1 - a 1 * b 0) * dotv u c := by
    simp only [dotv, det3]
    ring
  rw [ha, hb, hc, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at e0 e1 e2
  funext m
  fin_cases m
  · exact (mul_eq_zero.mp e0).resolve_left hD
  · exact (mul_eq_zero.mp e1).resolve_left hD
  · exact (mul_eq_zero.mp e2).resolve_left hD

/-- If `u` is orthogonal to `a` and to `b`, then `|a × b|² ⟨u, c⟩ = ⟨u, a × b⟩ det (a, b, c)`. -/
theorem triple_key {u a b : Fin 3 → ℝ} (ha : dotv u a = 0) (hb : dotv u b = 0) (c : Fin 3 → ℝ) :
    dotv (crossv a b) (crossv a b) * dotv u c = dotv u (crossv a b) * det3 a b c := by
  have e : dotv (crossv a b) (crossv a b) * dotv u c - dotv u (crossv a b) * det3 a b c
      = dotv b (crossv (crossv a b) c) * dotv u a - dotv a (crossv (crossv a b) c) * dotv u b := by
    simp only [dotv, crossv_0, crossv_1, crossv_2, det3]
    ring
  rw [ha, hb, mul_zero, mul_zero, sub_zero] at e
  exact sub_eq_zero.mp e

/-- A vector `u ≠ 0` that is orthogonal to `a` and `b` is a multiple of their vector product: the inner product
with `u` is the determinant with `a` and `b`, up to a factor other than `0`. -/
theorem triple_sign {u a b c : Fin 3 → ℝ} (hu : u ≠ 0) (ha : dotv u a = 0) (hb : dotv u b = 0)
    (hc : det3 a b c ≠ 0) :
    ∃ N τ : ℝ, 0 < N ∧ τ ≠ 0 ∧ ∀ v : Fin 3 → ℝ, N * dotv u v = τ * det3 a b v := by
  have h1 : dotv (crossv a b) c = det3 a b c := dotv_crossv a b c
  have hN : 0 < dotv (crossv a b) (crossv a b) := by
    have s0 := mul_self_nonneg (crossv a b 0)
    have s1 := mul_self_nonneg (crossv a b 1)
    have s2 := mul_self_nonneg (crossv a b 2)
    have hN0 : 0 ≤ dotv (crossv a b) (crossv a b) := by
      simp only [dotv]
      linarith
    rcases hN0.lt_or_eq with h | h
    · exact h
    · exfalso
      simp only [dotv] at h h1
      have z0 : crossv a b 0 = 0 := mul_self_eq_zero.mp (by linarith)
      have z1 : crossv a b 1 = 0 := mul_self_eq_zero.mp (by linarith)
      have z2 : crossv a b 2 = 0 := mul_self_eq_zero.mp (by linarith)
      rw [z0, z1, z2] at h1
      exact hc (by linarith)
  refine ⟨dotv (crossv a b) (crossv a b), dotv u (crossv a b), hN, ?_, fun v => triple_key ha hb v⟩
  intro h0
  have e := triple_key ha hb c
  rw [h0, zero_mul] at e
  exact hu (eq_zero_of_dotv hc ha hb ((mul_eq_zero.mp e).resolve_left (ne_of_gt hN)))

/-! ## Bounds for determinants -/

theorem abs_mul3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  have hA : 0 ≤ A := le_trans (abs_nonneg a) ha
  have hB : 0 ≤ B := le_trans (abs_nonneg b) hb
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg b) hA) hc (abs_nonneg c) (mul_nonneg hA hB)

/-- The determinant of three vectors with bounded coordinates. -/
theorem abs_det3_le {a b c : Fin 3 → ℝ} {A B C : ℝ} (ha : ∀ m, |a m| ≤ A) (hb : ∀ m, |b m| ≤ B)
    (hc : ∀ m, |c m| ≤ C) : |det3 a b c| ≤ 6 * (A * B * C) := by
  have t1 := abs_le.mp (abs_mul3_le (ha 0) (hb 1) (hc 2))
  have t2 := abs_le.mp (abs_mul3_le (ha 0) (hb 2) (hc 1))
  have t3 := abs_le.mp (abs_mul3_le (ha 1) (hb 0) (hc 2))
  have t4 := abs_le.mp (abs_mul3_le (ha 1) (hb 2) (hc 0))
  have t5 := abs_le.mp (abs_mul3_le (ha 2) (hb 0) (hc 1))
  have t6 := abs_le.mp (abs_mul3_le (ha 2) (hb 1) (hc 0))
  simp only [det3]
  rw [abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-! ## Orientations -/

/-- The determinant of the vectors from the point `i` to the points `j`, `k`, `l`: six times the oriented volume
of the tetrahedron with these four corners. -/
noncomputable def orient (x : Fin 16 → Fin 3 → ℝ) (i j k l : Fin 16) : ℝ :=
  det3 (fun m => x j m - x i m) (fun m => x k m - x i m) (fun m => x l m - x i m)

/-- The determinant of three vectors with integer coordinates. -/
def det3Z (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) : ℤ :=
  a0 * b1 * c2 - a0 * b2 * c1 - a1 * b0 * c2 + a1 * b2 * c0 + a2 * b0 * c1 - a2 * b1 * c0

/-- The orientation of four points of the candidate, in units of `10⁻⁴⁵`. -/
def orientZ (i j k l : Fin 16) : ℤ :=
  det3Z (XdecZ j 0 - XdecZ i 0) (XdecZ j 1 - XdecZ i 1) (XdecZ j 2 - XdecZ i 2)
    (XdecZ k 0 - XdecZ i 0) (XdecZ k 1 - XdecZ i 1) (XdecZ k 2 - XdecZ i 2)
    (XdecZ l 0 - XdecZ i 0) (XdecZ l 1 - XdecZ i 1) (XdecZ l 2 - XdecZ i 2)

theorem orient_Xdec (i j k l : Fin 16) : orient Xdec i j k l = (orientZ i j k l : ℝ) / 10 ^ 45 := by
  simp only [orient, det3, orientZ, det3Z, Xdec]
  push_cast
  ring

/-- The coordinates of the candidate are at most `1` in absolute value: in units of `10⁻¹⁵`. -/
theorem XdecZ_bounds : ∀ (i : Fin 16) (k : Fin 3), -10 ^ 15 ≤ XdecZ i k ∧ XdecZ i k ≤ 10 ^ 15 := by
  decide +kernel

theorem Xdec_abs_le (i : Fin 16) (k : Fin 3) : |Xdec i k| ≤ 1 := by
  obtain ⟨h1, h2⟩ := XdecZ_bounds i k
  have h1' : (-10 ^ 15 : ℝ) ≤ (XdecZ i k : ℝ) := by exact_mod_cast h1
  have h2' : (XdecZ i k : ℝ) ≤ 10 ^ 15 := by exact_mod_cast h2
  have h15 : (0 : ℝ) < 10 ^ 15 := by positivity
  unfold Xdec
  rw [abs_le, le_div_iff₀ h15, div_le_iff₀ h15]
  constructor <;> linarith

section Close

variable {x : Fin 16 → Fin 3 → ℝ}

/-- The orientation of four points of `x` differs from that of the candidate by at most `10⁻⁷`. -/
theorem orient_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) (i j k l : Fin 16) :
    |orient x i j k l - orient Xdec i j k l| ≤ 1 / 10 ^ 7 := by
  have d0 : ∀ (p q : Fin 16) (m : Fin 3), |Xdec p m - Xdec q m| ≤ 2 := fun p q m => by
    have h1 := abs_le.mp (Xdec_abs_le p m)
    have h2 := abs_le.mp (Xdec_abs_le q m)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have d1 : ∀ (p q : Fin 16) (m : Fin 3), |x p m - x q m - (Xdec p m - Xdec q m)| ≤ 2 / 10 ^ 10 :=
    fun p q m => by
      have h1 := abs_le.mp (hd p m)
      have h2 := abs_le.mp (hd q m)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have d2 : ∀ (p q : Fin 16) (m : Fin 3), |x p m - x q m| ≤ 3 := fun p q m => by
    have h1 := abs_le.mp (d0 p q m)
    have h2 := abs_le.mp (d1 p q m)
    have e : (2 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key : orient x i j k l - orient Xdec i j k l
      = det3 (fun m => x j m - x i m - (Xdec j m - Xdec i m)) (fun m => x k m - x i m) (fun m => x l m - x i m)
        + det3 (fun m => Xdec j m - Xdec i m) (fun m => x k m - x i m - (Xdec k m - Xdec i m))
            (fun m => x l m - x i m)
        + det3 (fun m => Xdec j m - Xdec i m) (fun m => Xdec k m - Xdec i m)
            (fun m => x l m - x i m - (Xdec l m - Xdec i m)) := by
    simp only [orient, det3]
    ring
  have e1 := abs_le.mp (abs_det3_le (a := fun m => x j m - x i m - (Xdec j m - Xdec i m))
    (b := fun m => x k m - x i m) (c := fun m => x l m - x i m)
    (fun m => d1 j i m) (fun m => d2 k i m) (fun m => d2 l i m))
  have e2 := abs_le.mp (abs_det3_le (a := fun m => Xdec j m - Xdec i m)
    (b := fun m => x k m - x i m - (Xdec k m - Xdec i m)) (c := fun m => x l m - x i m)
    (fun m => d0 j i m) (fun m => d1 k i m) (fun m => d2 l i m))
  have e3 := abs_le.mp (abs_det3_le (a := fun m => Xdec j m - Xdec i m) (b := fun m => Xdec k m - Xdec i m)
    (c := fun m => x l m - x i m - (Xdec l m - Xdec i m))
    (fun m => d0 j i m) (fun m => d0 k i m) (fun m => d1 l i m))
  have e : 6 * ((2 : ℝ) / 10 ^ 10 * 3 * 3) + 6 * (2 * (2 / 10 ^ 10) * 3) + 6 * (2 * 2 * (2 / 10 ^ 10))
      ≤ 1 / 10 ^ 7 := by norm_num
  rw [key, abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- An orientation that is at least `1/10` for the candidate is positive for `x`. -/
theorem orient_pos (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) {i j k l : Fin 16}
    (h : 10 ^ 44 ≤ orientZ i j k l) : 0 < orient x i j k l := by
  have h1 := (abs_le.mp (orient_close hd i j k l)).1
  rw [orient_Xdec] at h1
  have h2 : (10 : ℝ) ^ 44 ≤ (orientZ i j k l : ℝ) := by exact_mod_cast h
  have h3 : (1 : ℝ) / 10 ≤ (orientZ i j k l : ℝ) / 10 ^ 45 := by
    have e : (1 : ℝ) / 10 = 10 ^ 44 / 10 ^ 45 := by norm_num
    rw [e]
    gcongr
  have h4 : (1 : ℝ) / 10 ^ 7 < 1 / 10 := by norm_num
  linarith

/-- An orientation that is at most `-1/10` for the candidate is negative for `x`. -/
theorem orient_neg (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) {i j k l : Fin 16}
    (h : orientZ i j k l ≤ -10 ^ 44) : orient x i j k l < 0 := by
  have h1 := (abs_le.mp (orient_close hd i j k l)).2
  rw [orient_Xdec] at h1
  have h2 : (orientZ i j k l : ℝ) ≤ -10 ^ 44 := by exact_mod_cast h
  have h3 : (orientZ i j k l : ℝ) / 10 ^ 45 ≤ -(1 / 10) := by
    have e : -((1 : ℝ) / 10) = -10 ^ 44 / 10 ^ 45 := by norm_num
    rw [e]
    gcongr
  have h4 : (1 : ℝ) / 10 ^ 7 < 1 / 10 := by norm_num
  linarith

end Close

/-! ## The facts about the table

Each fact is one evaluation of the kernel. The quantifiers over the lists are written with `List.all` and
`List.any`, and the theorem after an evaluation states the fact in the form that the proof uses. -/

theorem triSide_all : (polyTriangles.all fun t => decide
    ((∀ l : Fin 16, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ orientZ t.1 t.2.1 t.2.2 l ≤ -10 ^ 44) ∨
      (∀ l : Fin 16, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ 10 ^ 44 ≤ orientZ t.1 t.2.1 t.2.2 l))) = true := by
  decide +kernel

/-- For each of the 28 triangles all other points of the candidate lie on one side of its plane, at a distance:
the orientation is at most `-1/10` for all of them or at least `1/10` for all of them. -/
theorem tri_side : ∀ t ∈ polyTriangles,
    (∀ l : Fin 16, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ orientZ t.1 t.2.1 t.2.2 l ≤ -10 ^ 44) ∨
      (∀ l : Fin 16, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ 10 ^ 44 ≤ orientZ t.1 t.2.1 t.2.2 l) :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp triSide_all t ht)

theorem triOther_all : (polyTriangles.all fun t => decide
    (∃ l : Fin 16, l ≠ t.1 ∧ l ≠ t.2.1 ∧ l ≠ t.2.2)) = true := by
  decide +kernel

/-- Every triangle leaves out a point. -/
theorem tri_other : ∀ t ∈ polyTriangles, ∃ l : Fin 16, l ≠ t.1 ∧ l ≠ t.2.1 ∧ l ≠ t.2.2 :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp triOther_all t ht)

theorem nonface_all : ((List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    (List.finRange 16).all fun k => decide (i < j → j < k → (i, j, k) ∉ polyTriangles →
      (∃ l : Fin 16, 10 ^ 44 ≤ orientZ i j k l) ∧ (∃ l : Fin 16, orientZ i j k l ≤ -10 ^ 44))) = true := by
  decide +kernel

/-- A triple `i < j < k` that is not one of the 28 triangles has points of the candidate on both sides of its
plane. -/
theorem nonface_witness (i j k : Fin 16) (hij : i < j) (hjk : j < k) (hT : (i, j, k) ∉ polyTriangles) :
    (∃ l : Fin 16, 10 ^ 44 ≤ orientZ i j k l) ∧ (∃ l : Fin 16, orientZ i j k l ≤ -10 ^ 44) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp nonface_all i
    (List.mem_finRange i)) j (List.mem_finRange j)) k (List.mem_finRange k)) hij hjk hT

/-- The certificates of the pairs `i < j` that are not edges: `(i, j, a, b, c)` such that the vector from `i` to
`j` is a combination with positive coefficients of the vectors from `i` to `a`, `b`, `c`. -/
def nonEdgeCert : List (Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0, 1, 4, 5, 6), (0, 2, 12, 14, 13), (0, 3, 8, 11, 9), (0, 6, 1, 11, 12), (0, 7, 2, 5, 11), (0, 9, 3, 14, 4),
   (0, 10, 1, 7, 14), (0, 13, 3, 10, 5), (0, 15, 2, 5, 8), (1, 2, 8, 9, 10), (1, 3, 12, 13, 15),
   (1, 6, 3, 4, 10), (1, 7, 0, 10, 13), (1, 8, 2, 15, 5), (1, 11, 0, 6, 15), (1, 12, 2, 11, 4),
   (1, 14, 3, 4, 9), (2, 3, 4, 6, 7), (2, 4, 3, 9, 14), (2, 5, 0, 7, 9), (2, 8, 3, 5, 12), (2, 11, 1, 12, 6),
   (2, 13, 0, 7, 10), (2, 15, 1, 8, 7), (3, 4, 1, 6, 8), (3, 5, 2, 8, 15), (3, 9, 2, 4, 13), (3, 10, 0, 13, 7),
   (3, 12, 1, 6, 11), (3, 14, 0, 9, 6), (4, 6, 0, 14, 13), (4, 7, 9, 15, 12), (4, 8, 0, 1, 5), (4, 10, 0, 9, 1),
   (4, 11, 0, 2, 15), (4, 12, 0, 14, 1), (4, 13, 1, 8, 2), (4, 15, 1, 5, 3), (5, 6, 8, 14, 13),
   (5, 7, 1, 15, 12), (5, 9, 0, 4, 1), (5, 10, 1, 3, 14), (5, 11, 0, 1, 8), (5, 12, 0, 9, 3), (5, 13, 0, 1, 15),
   (5, 14, 0, 4, 2), (6, 8, 2, 11, 3), (6, 9, 0, 13, 2), (6, 10, 0, 7, 2), (6, 13, 1, 3, 7), (6, 14, 0, 2, 12),
   (6, 15, 0, 3, 10), (7, 8, 1, 12, 3), (7, 9, 2, 3, 10), (7, 11, 0, 6, 3), (7, 12, 0, 2, 6), (7, 14, 1, 2, 11),
   (7, 15, 0, 3, 13), (8, 9, 0, 5, 7), (8, 10, 4, 13, 6), (8, 12, 0, 1, 11), (8, 13, 0, 15, 3),
   (8, 14, 0, 1, 6), (9, 11, 5, 12, 7), (9, 12, 1, 14, 2), (9, 13, 0, 10, 1), (9, 15, 0, 7, 1),
   (10, 11, 0, 6, 3), (10, 12, 2, 3, 4), (10, 14, 0, 9, 2), (10, 15, 1, 2, 13), (11, 13, 2, 5, 3),
   (11, 14, 0, 3, 12), (11, 15, 0, 8, 3), (12, 13, 6, 9, 8), (12, 15, 0, 11, 10), (13, 14, 0, 9, 2),
   (14, 15, 4, 11, 10)]

theorem nonEdgeCert_all : (nonEdgeCert.all fun q => decide
    (10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ 10 ^ 44 ≤ orientZ q.1 q.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.1 q.2.2.2.2 ∧ 10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.1)) = true := by
  decide +kernel

/-- The four determinants of a certificate are at least `1/10`: that of `a, b, c`, and those in which `j` takes
the place of `a`, of `b` and of `c`. -/
theorem nonEdgeCert_ok : ∀ q ∈ nonEdgeCert,
    10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ 10 ^ 44 ≤ orientZ q.1 q.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.1 q.2.2.2.2 ∧ 10 ^ 44 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.1 :=
  fun q hq => of_decide_eq_true (List.all_eq_true.mp nonEdgeCert_all q hq)

theorem nonEdgeCover_all : ((List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    decide (i < j → (i, j) ∉ polyEdges → (nonEdgeCert.any fun q => decide (q.1 = i ∧ q.2.1 = j)) = true))
      = true := by
  decide +kernel

/-- Every pair `i < j` that is not an edge has a certificate. -/
theorem nonEdgeCert_cover (i j : Fin 16) (hij : i < j) (hE : (i, j) ∉ polyEdges) :
    ∃ q ∈ nonEdgeCert, q.1 = i ∧ q.2.1 = j := by
  have h : (nonEdgeCert.any fun q => decide (q.1 = i ∧ q.2.1 = j)) = true :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp nonEdgeCover_all i (List.mem_finRange i)) j
      (List.mem_finRange j)) hij hE
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.mp h
  exact ⟨q, hq, of_decide_eq_true h1⟩

theorem edgeFaces_all : (polyEdges.all fun e => polyTriangles.any fun f => polyTriangles.any fun g =>
    decide (∀ l : Fin 16, ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2))
      ↔ (l = e.1 ∨ l = e.2))) = true := by
  decide +kernel

/-- Every edge is the intersection of two of the triangles. -/
theorem edge_faces : ∀ e ∈ polyEdges, ∃ f ∈ polyTriangles, ∃ g ∈ polyTriangles, ∀ l : Fin 16,
    ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ (l = e.1 ∨ l = e.2) := by
  intro e he
  obtain ⟨f, hf, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp edgeFaces_all e he)
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.mp h1
  exact ⟨f, hf, g, hg, of_decide_eq_true h2⟩

theorem vertexFaces_all : ((List.finRange 16).all fun i => polyTriangles.any fun f => polyTriangles.any fun g =>
    decide (∀ l : Fin 16, ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ l = i))
      = true := by
  decide +kernel

/-- Every point is the intersection of two of the triangles. -/
theorem vertex_faces (i : Fin 16) : ∃ f ∈ polyTriangles, ∃ g ∈ polyTriangles, ∀ l : Fin 16,
    ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ l = i := by
  obtain ⟨f, hf, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp vertexFaces_all i (List.mem_finRange i))
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.mp h1
  exact ⟨f, hf, g, hg, of_decide_eq_true h2⟩

/-- Every edge lies in exactly two of the triangles. -/
theorem edge_two_triangles : (polyEdges.all fun e => decide ((polyTriangles.filter fun t =>
    (e.1 = t.1 ∨ e.1 = t.2.1 ∨ e.1 = t.2.2) ∧ (e.2 = t.1 ∨ e.2 = t.2.1 ∨ e.2 = t.2.2)).length = 2)) = true := by
  decide +kernel

/-- The numbers of the edges at the sixteen points: the four vertices of the tetrahedron have six neighbours, and
the other twelve points have five. -/
theorem polyDegrees : (List.finRange 16).map (fun v => (polyEdges.filter fun e => e.1 = v ∨ e.2 = v).length)
    = [6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] := by
  decide +kernel

/-! ## Faces -/

section Faces

variable {x : Fin 16 → Fin 3 → ℝ}

/-- The points common to two faces form a face, if there is such a point. -/
theorem isFace_inter {S T : Set (Fin 16)} (hS : IsFace x S) (hT : IsFace x T) (hne : (S ∩ T).Nonempty) :
    IsFace x (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := id hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  have hsum : ∀ i, ∑ k, (u k + v k) * x i k = ∑ k, u k * x i k + ∑ k, v k * x i k := fun i => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  by_cases huv : (fun k => u k + v k) = 0
  · -- the two functionals cancel: then all points lie in both planes
    have z : ∀ k, u k + v k = 0 := fun k => congrFun huv k
    have hz : ∀ i, ∑ k, u k * x i k + ∑ k, v k * x i k = 0 := fun i => by
      rw [← hsum i]
      exact Finset.sum_eq_zero fun k _ => by rw [z k, zero_mul]
    obtain ⟨i0, hi0S, hi0T⟩ := hne
    have hcd : c + d = 0 := by
      have e1 := (h i0).2.mpr hi0S
      have e2 := (h' i0).2.mpr hi0T
      have e3 := hz i0
      linarith
    have hall : ∀ i, i ∈ S ∩ T := fun i => by
      have a1 := (h i).1
      have a2 := (h' i).1
      have e3 := hz i
      exact ⟨(h i).2.mp (by linarith), (h' i).2.mp (by linarith)⟩
    have hS' : S ∩ T = S := Set.ext fun i => ⟨fun hi => hi.1, fun _ => hall i⟩
    rw [hS']
    exact hS
  · refine ⟨hne, fun k => u k + v k, c + d, huv, fun i => ?_⟩
    show ∑ k, (u k + v k) * x i k ≤ c + d ∧ (∑ k, (u k + v k) * x i k = c + d ↔ i ∈ S ∩ T)
    rw [hsum i]
    have a1 := (h i).1
    have a2 := (h' i).1
    refine ⟨by linarith, fun he => ⟨(h i).2.mp (by linarith), (h' i).2.mp (by linarith)⟩, fun hi => ?_⟩
    rw [(h i).2.mpr hi.1, (h' i).2.mpr hi.2]

/-- Three points span a face if all other points lie strictly on one side of their plane. The number `s` is the
sign of this side. -/
theorem isFace_triangle {i j k : Fin 16} {s : ℝ}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ s * orient x i j k l < 0)
    (hl : ∃ l : Fin 16, l ≠ i ∧ l ≠ j ∧ l ≠ k) : IsFace x {i, j, k} := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, ∀ m, u m
      = s * crossv (fun m => x j m - x i m) (fun m => x k m - x i m) m := ⟨_, fun _ => rfl⟩
  have key : ∀ l, ∑ m, u m * x l m = ∑ m, u m * x i m + s * orient x i j k l := by
    intro l
    have e : dotv (crossv (fun m => x j m - x i m) (fun m => x k m - x i m)) (fun m => x l m - x i m)
        = orient x i j k l := dotv_crossv _ _ _
    rw [← e, Fin.sum_univ_three, Fin.sum_univ_three, hu, hu, hu]
    simp only [dotv]
    ring
  have oi : orient x i j k i = 0 := by
    simp only [orient, det3]
    ring
  have oj : orient x i j k j = 0 := by
    simp only [orient, det3]
    ring
  have ok : orient x i j k k = 0 := by
    simp only [orient, det3]
    ring
  refine ⟨⟨i, Set.mem_insert _ _⟩, u, ∑ m, u m * x i m, ?_, fun l => ?_⟩
  · intro h0
    obtain ⟨l, n1, n2, n3⟩ := hl
    have hk := key l
    rw [h0] at hk
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hk
    rcases h l with e | e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
    · linarith
  · rw [key l]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h l with e | e | e | e
    · rw [e, oi, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inl rfl, fun _ => rfl⟩
    · rw [e, oj, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
    · rw [e, ok, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
    · refine ⟨by linarith, fun he => absurd he (by linarith), fun hm => ?_⟩
      exfalso
      rcases hm with e' | e' | e'
      · rw [e', oi, mul_zero] at e
        exact lt_irrefl _ e
      · rw [e', oj, mul_zero] at e
        exact lt_irrefl _ e
      · rw [e', ok, mul_zero] at e
        exact lt_irrefl _ e

end Faces

section Main

variable {x : Fin 16 → Fin 3 → ℝ}

/-- **The 28 triangles are faces.** -/
theorem tri_face (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) :
    ∀ t ∈ polyTriangles, IsFace x {t.1, t.2.1, t.2.2} := by
  intro t ht
  rcases tri_side t ht with h | h
  · refine isFace_triangle (s := 1) (fun l => ?_) (tri_other t ht)
    rcases h l with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (by rw [one_mul]; exact orient_neg hd e)))
  · refine isFace_triangle (s := -1) (fun l => ?_) (tri_other t ht)
    rcases h l with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (by have := orient_pos hd e; linarith)))

theorem three_zero {p q r P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hp : p ≤ 0) (hq : q ≤ 0)
    (hr : r ≤ 0) (h : 0 = P * p + Q * q + R * r) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have p1 := mul_nonpos_of_nonneg_of_nonpos hP.le hp
  have p2 := mul_nonpos_of_nonneg_of_nonpos hQ.le hq
  have p3 := mul_nonpos_of_nonneg_of_nonpos hR.le hr
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (by linarith : P * p = 0)).resolve_left (ne_of_gt hP)
  · exact (mul_eq_zero.mp (by linarith : Q * q = 0)).resolve_left (ne_of_gt hQ)
  · exact (mul_eq_zero.mp (by linarith : R * r = 0)).resolve_left (ne_of_gt hR)

/-- Three distinct elements of a set of labels, in increasing order. -/
theorem sorted3 {S : Set (Fin 16)} {a b c : Fin 16} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ i j k, i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ i < j ∧ j < k := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, ha, hb, hc, h1, h3⟩
  · exact ⟨a, c, b, ha, hc, hb, h2, h3⟩
  · exact absurd (lt_trans h1 h3) (lt_asymm h2)
  · exact ⟨c, a, b, hc, ha, hb, h2, h1⟩
  · exact ⟨b, a, c, hb, ha, hc, h1, h2⟩
  · exact absurd (lt_trans h2 h3) (lt_asymm h1)
  · exact ⟨b, c, a, hb, hc, ha, h3, h2⟩
  · exact ⟨c, b, a, hc, hb, ha, h3, h1⟩

/-- **There are no other faces**: a face consists of one point, of the two points of an edge, or of the three
points of a triangle. -/
theorem face_classify (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) {S : Set (Fin 16)} (hS : IsFace x S) :
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ polyEdges ∧ S = {i, j})
      ∨ (∃ i j k, (i, j, k) ∈ polyTriangles ∧ S = {i, j, k}) := by
  obtain ⟨hne, u, c, hu, h⟩ := hS
  -- the functional on the vectors from a point of `S`
  have rel : ∀ i ∈ S, ∀ l, dotv u (fun m => x l m - x i m) ≤ 0
      ∧ (dotv u (fun m => x l m - x i m) = 0 ↔ l ∈ S) := by
    intro i hi l
    have e : dotv u (fun m => x l m - x i m) = ∑ k, u k * x l k - ∑ k, u k * x i k := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [dotv]
      ring
    have hi' := (h i).2.mpr hi
    have hl1 := (h l).1
    rw [e, hi']
    refine ⟨by linarith, fun h0 => (h l).2.mp (by linarith), fun hl => ?_⟩
    rw [(h l).2.mpr hl, sub_self]
  -- two points of `S` are the ends of an edge
  have pair : ∀ i j, i ∈ S → j ∈ S → i < j → (i, j) ∈ polyEdges := by
    intro i j hi hj hij
    by_contra hE
    obtain ⟨⟨i', j', a, b, cc⟩, hq, h1, h2⟩ := nonEdgeCert_cover i j hij hE
    dsimp only at h1 h2
    subst h1
    subst h2
    obtain ⟨c1, c2, c3, c4⟩ := nonEdgeCert_ok _ hq
    dsimp only at c1 c2 c3 c4
    have D : 0 < det3 (fun m => x a m - x i' m) (fun m => x b m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c1
    have Da : 0 < det3 (fun m => x j' m - x i' m) (fun m => x b m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c2
    have Db : 0 < det3 (fun m => x a m - x i' m) (fun m => x j' m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c3
    have Dc : 0 < det3 (fun m => x a m - x i' m) (fun m => x b m - x i' m) (fun m => x j' m - x i' m) :=
      orient_pos hd c4
    have cr := cramer_dot u (fun m => x j' m - x i' m) (fun m => x a m - x i' m) (fun m => x b m - x i' m)
      (fun m => x cc m - x i' m)
    rw [(rel i' hi j').2.mpr hj, mul_zero] at cr
    obtain ⟨z1, z2, z3⟩ := three_zero Da Db Dc (rel i' hi a).1 (rel i' hi b).1 (rel i' hi cc).1 cr
    exact hu (eq_zero_of_dotv (ne_of_gt D) z1 z2 z3)
  -- three points of `S` are the corners of a triangle, and `S` has no further point
  have triple : ∀ i j k, i ∈ S → j ∈ S → k ∈ S → i < j → j < k →
      (i, j, k) ∈ polyTriangles ∧ ∀ l ∈ S, l = i ∨ l = j ∨ l = k := by
    intro i j k hi hj hk hij hjk
    have ej := (rel i hi j).2.mpr hj
    have ek := (rel i hi k).2.mpr hk
    by_cases hT : (i, j, k) ∈ polyTriangles
    · refine ⟨hT, fun l hl => ?_⟩
      have hside := tri_side _ hT
      dsimp only at hside
      obtain ⟨l0, n1, n2, n3⟩ := tri_other _ hT
      dsimp only at n1 n2 n3
      have hne0 : ∀ l : Fin 16, l = i ∨ l = j ∨ l = k ∨ orient x i j k l ≠ 0 := by
        intro l
        rcases hside with h | h
        · rcases h l with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr (ne_of_lt (orient_neg hd e))))
        · rcases h l with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr (ne_of_gt (orient_pos hd e))))
      have h0 : orient x i j k l0 ≠ 0 := by
        rcases hne0 l0 with e | e | e | e
        · exact absurd e n1
        · exact absurd e n2
        · exact absurd e n3
        · exact e
      obtain ⟨N, τ, -, hτ, hv⟩ := triple_sign hu ej ek h0
      rcases hne0 l with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exfalso
        have e1 : N * dotv u (fun m => x l m - x i m) = τ * orient x i j k l := hv _
        rw [(rel i hi l).2.mpr hl, mul_zero] at e1
        exact mul_ne_zero hτ e e1.symm
    · exfalso
      obtain ⟨⟨lp, hp⟩, ⟨lm, hm⟩⟩ := nonface_witness i j k hij hjk hT
      have op := orient_pos hd hp
      have om := orient_neg hd hm
      obtain ⟨N, τ, hN, hτ, hv⟩ := triple_sign hu ej ek (ne_of_gt op)
      have e1 : N * dotv u (fun m => x lp m - x i m) = τ * orient x i j k lp := hv _
      have e2 : N * dotv u (fun m => x lm m - x i m) = τ * orient x i j k lm := hv _
      have t1 : τ * orient x i j k lp ≤ 0 := by
        rw [← e1]
        exact mul_nonpos_of_nonneg_of_nonpos hN.le (rel i hi lp).1
      have t2 : τ * orient x i j k lm ≤ 0 := by
        rw [← e2]
        exact mul_nonpos_of_nonneg_of_nonpos hN.le (rel i hi lm).1
      have ht1 : τ ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.mp hc) op
        linarith
      have ht2 : 0 ≤ τ := by
        by_contra hc
        have := mul_pos_of_neg_of_neg (not_le.mp hc) om
        linarith
      exact hτ (le_antisymm ht1 ht2)
  -- the three cases
  obtain ⟨i0, hi0⟩ := hne
  by_cases h1 : ∃ j, j ∈ S ∧ j ≠ i0
  · obtain ⟨j0, hj0, hji⟩ := h1
    by_cases h2 : ∃ k, k ∈ S ∧ k ≠ i0 ∧ k ≠ j0
    · obtain ⟨k0, hk0, hki, hkj⟩ := h2
      obtain ⟨i, j, k, hi, hj, hk, hij, hjk⟩ := sorted3 hi0 hj0 hk0 (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj)
      obtain ⟨hT, hall⟩ := triple i j k hi hj hk hij hjk
      refine Or.inr (Or.inr ⟨i, j, k, hT, Set.ext fun l => ?_⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨hall l, ?_⟩
      rintro (e | e | e)
      · rw [e]; exact hi
      · rw [e]; exact hj
      · rw [e]; exact hk
    · have hall : ∀ l ∈ S, l = i0 ∨ l = j0 := by
        intro l hl
        by_contra hc
        exact h2 ⟨l, hl, fun e => hc (Or.inl e), fun e => hc (Or.inr e)⟩
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · refine Or.inr (Or.inl ⟨j0, i0, pair j0 i0 hj0 hi0 hlt, Set.ext fun l => ?_⟩)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hl => (hall l hl).symm, ?_⟩
        rintro (e | e)
        · rw [e]; exact hj0
        · rw [e]; exact hi0
      · refine Or.inr (Or.inl ⟨i0, j0, pair i0 j0 hi0 hj0 hgt, Set.ext fun l => ?_⟩)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hl => hall l hl, ?_⟩
        rintro (e | e)
        · rw [e]; exact hi0
        · rw [e]; exact hj0
  · refine Or.inl ⟨i0, Set.ext fun l => ?_⟩
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hl => ?_, fun e => ?_⟩
    · by_contra hc
      exact h1 ⟨l, hl, hc⟩
    · rw [e]
      exact hi0

/-- **The polyhedron.** The faces of a configuration within `10⁻¹⁰` of the candidate are its sixteen points, the
42 edges and the 28 triangles. -/
theorem polyhedron_of_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) : Polyhedron x := by
  intro S
  refine ⟨face_classify hd, ?_⟩
  rintro (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩ | ⟨i, j, k, ht, rfl⟩)
  · obtain ⟨f, hf, g, hg, hfg⟩ := vertex_faces i
    have e : ({f.1, f.2.1, f.2.2} : Set (Fin 16)) ∩ {g.1, g.2.1, g.2.2} = {i} := Set.ext fun l => by
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hfg l
    rw [← e]
    exact isFace_inter (tri_face hd f hf) (tri_face hd g hg) ⟨i, by rw [e]; exact Set.mem_singleton i⟩
  · obtain ⟨f, hf, g, hg, hfg⟩ := edge_faces (i, j) he
    have e : ({f.1, f.2.1, f.2.2} : Set (Fin 16)) ∩ {g.1, g.2.1, g.2.2} = {i, j} := Set.ext fun l => by
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hfg l
    rw [← e]
    exact isFace_inter (tri_face hd f hf) (tri_face hd g hg) ⟨i, by rw [e]; exact Set.mem_insert _ _⟩
  · exact tri_face hd (i, j, k) ht

end Main

/-! ## The inner products -/

/-- The inner product of two points of the candidate, in units of `10⁻³⁰`. -/
def ipZ (i j : Fin 16) : ℤ := XdecZ i 0 * XdecZ j 0 + XdecZ i 1 * XdecZ j 1 + XdecZ i 2 * XdecZ j 2

theorem ip_Xdec (i j : Fin 16) : ∑ k, Xdec i k * Xdec j k = (ipZ i j : ℝ) / 10 ^ 30 := by
  rw [Fin.sum_univ_three]
  simp only [Xdec, ipZ]
  push_cast
  ring

/-- The inner products of the candidate: between `0.4725` and `0.6569` for the edges, at most `0.00192` for the
other pairs. -/
theorem ipZ_table : ∀ i j : Fin 16, i < j →
    ((i, j) ∈ polyEdges → 4725 * 10 ^ 26 ≤ ipZ i j ∧ ipZ i j ≤ 6569 * 10 ^ 26)
      ∧ ((i, j) ∉ polyEdges → ipZ i j ≤ 192 * 10 ^ 25) := by
  decide +kernel

section Inner

variable {x : Fin 16 → Fin 3 → ℝ}

/-- The inner product of two points of `x` differs from that of the candidate by at most `10⁻⁹`. -/
theorem ip_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) (i j : Fin 16) :
    |∑ k, x i k * x j k - ∑ k, Xdec i k * Xdec j k| ≤ 1 / 10 ^ 9 := by
  have hk : ∀ k, |x i k * x j k - Xdec i k * Xdec j k| ≤ 3 / 10 ^ 10 := by
    intro k
    have hx : |x j k| ≤ 2 := by
      have h1 := abs_le.mp (hd j k)
      have h2 := abs_le.mp (Xdec_abs_le j k)
      have e : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have p1 : |(x i k - Xdec i k) * x j k| ≤ 1 / 10 ^ 10 * 2 := by
      rw [abs_mul]
      exact mul_le_mul (hd i k) hx (abs_nonneg _) (by positivity)
    have p2 : |Xdec i k * (x j k - Xdec j k)| ≤ 1 * (1 / 10 ^ 10) := by
      rw [abs_mul]
      exact mul_le_mul (Xdec_abs_le i k) (hd j k) (abs_nonneg _) zero_le_one
    have q1 := abs_le.mp p1
    have q2 := abs_le.mp p2
    have e : x i k * x j k - Xdec i k * Xdec j k
        = (x i k - Xdec i k) * x j k + Xdec i k * (x j k - Xdec j k) := by ring
    have n : (1 : ℝ) / 10 ^ 10 * 2 + 1 * (1 / 10 ^ 10) = 3 / 10 ^ 10 := by norm_num
    rw [e, abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have h0 := abs_le.mp (hk 0)
  have h1 := abs_le.mp (hk 1)
  have h2 := abs_le.mp (hk 2)
  have n : (3 : ℝ) / 10 ^ 10 + 3 / 10 ^ 10 + 3 / 10 ^ 10 ≤ 1 / 10 ^ 9 := by norm_num
  rw [Fin.sum_univ_three, Fin.sum_univ_three, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- **The inner products of the pairs of points** of a configuration within `10⁻¹⁰` of the candidate. -/
theorem edgeAngles_of_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) : EdgeAngles x := by
  intro i j hij
  have hc := abs_le.mp (ip_close hd i j)
  rw [ip_Xdec] at hc
  obtain ⟨h1, h2⟩ := ipZ_table i j hij
  have h30 : (0 : ℝ) < 10 ^ 30 := by positivity
  have n9 : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 5 := by norm_num
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨a, b⟩ := h1 he
    have a' : (4725 * 10 ^ 26 : ℝ) ≤ (ipZ i j : ℝ) := by exact_mod_cast a
    have b' : (ipZ i j : ℝ) ≤ 6569 * 10 ^ 26 := by exact_mod_cast b
    have a'' : (4725 : ℝ) / 10 ^ 4 ≤ (ipZ i j : ℝ) / 10 ^ 30 := by
      have e : (4725 : ℝ) / 10 ^ 4 = 4725 * 10 ^ 26 / 10 ^ 30 := by norm_num
      rw [e]
      gcongr
    have b'' : (ipZ i j : ℝ) / 10 ^ 30 ≤ 6569 / 10 ^ 4 := by
      have e : (6569 : ℝ) / 10 ^ 4 = 6569 * 10 ^ 26 / 10 ^ 30 := by norm_num
      rw [e]
      gcongr
    have m1 : (472 : ℝ) / 1000 + 1 / 10 ^ 5 ≤ 4725 / 10 ^ 4 := by norm_num
    have m2 : (6569 : ℝ) / 10 ^ 4 + 1 / 10 ^ 5 ≤ 657 / 1000 := by norm_num
    constructor <;> linarith [hc.1, hc.2]
  · have a := h2 he
    have a' : (ipZ i j : ℝ) ≤ 192 * 10 ^ 25 := by exact_mod_cast a
    have a'' : (ipZ i j : ℝ) / 10 ^ 30 ≤ 192 / 10 ^ 5 := by
      have e : (192 : ℝ) / 10 ^ 5 = 192 * 10 ^ 25 / 10 ^ 30 := by norm_num
      rw [e]
      gcongr
    have m1 : (192 : ℝ) / 10 ^ 5 + 1 / 10 ^ 5 ≤ 2 / 1000 := by norm_num
    linarith [hc.1, hc.2]

end Inner

end N16.Analytic
