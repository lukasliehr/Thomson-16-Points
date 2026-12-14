module
public import N11.ParallelResearch1.Circ.LP
public import N16.Minimizer

/-!
# Five-degree zonal lower bound

The integer columns of each certificate are used as *unnormalized* factors.
The Gram denominator is 2³⁰. Each order contributes a sum of squares by
the harmonic addition formula proved by polynomial identities in Lean4CAP.
-/

@[expose] public section
namespace N16.Zonal
open Finset CAP.Wsos
open scoped RealInnerProductSpace
abbrev Index := Fin 16
abbrev Points := Index → EuclideanSpace ℝ (Fin 3)
abbrev Factors := ℕ → ℕ → ℕ → ℝ

def rank : ℕ → ℕ
  | 0 => 9
  | 1 => 3
  | 2 => 4
  | 3 => 3
  | _ => 2

noncomputable def poly (d : ℕ) (t : ℝ) : ℝ :=
  qV t 1 (d+1) / (Nat.factorial (d+1) : ℝ)

noncomputable def gram (F : Factors) (i j d : ℕ) : ℝ :=
  ∑ r ∈ range (rank d), F d r i * F d r j

noncomputable def trace (F : Factors) : ℝ :=
  ∑ i ∈ range 16, ∑ d ∈ range 5, gram F i i d

noncomputable def weight (F : Factors) (i j : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ range 5, gram F i j d * poly d t

noncomputable def G (F : Factors) (x : Points) (i j : Index) : ℝ :=
  weight F i j ⟪x i, x j⟫

theorem poly_one {d : ℕ} (h : d < 5) : poly d 1 = 1 := by
  interval_cases d <;> norm_num [poly, qV, qPair, Nat.factorial]

theorem gram_nonneg (x : Points) (hx : ∀ i, ‖x i‖ = 1) (α : Index → ℝ)
    (d : ℕ) (hd : d < 5) :
    0 ≤ ∑ i, ∑ j, α i * α j * poly d ⟪x i, x j⟫ := by
  have H := qV_quad_nonneg (d+1) (by omega) α (fun i => x i 0) (fun i => x i 1) (fun i => x i 2)
  have he (i j : Index) :
      qV (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2)
        ((x i 0 ^ 2 + x i 1 ^ 2 + x i 2 ^ 2) * (x j 0 ^ 2 + x j 1 ^ 2 + x j 2 ^ 2)) (d+1)
        = qV ⟪x i, x j⟫ 1 (d+1) := by
    rw [N11.Circ.norm_coords (hx i), N11.Circ.norm_coords (hx j),
      N11.Circ.inner_coords,one_mul]
  simp only [he] at H
  simp only [poly, ← mul_div_assoc, ← sum_div]
  exact div_nonneg H (Nat.cast_nonneg _)

theorem all_nonneg (x : Points) (hx : ∀ i, ‖x i‖ = 1) (F : Factors) :
    0 ≤ ∑ i, ∑ j, G F x i j := by
  have swap {A B : Type} [Fintype A] (T : Finset B) (f : A → A → B → ℝ) :
      ∑ i, ∑ j, ∑ k ∈ T, f i j k = ∑ k ∈ T, ∑ i, ∑ j, f i j k := by
    rw [sum_comm (s := T)]
    exact sum_congr rfl fun i _ => sum_comm
  unfold G weight
  rw [swap]
  refine sum_nonneg fun d hd => ?_
  simp only [gram,sum_mul]
  rw [swap]
  exact sum_nonneg fun r _ => gram_nonneg x hx (fun i => F d r i) d (mem_range.mp hd)

theorem trace_bound (x : Points) (hx : ∀ i, ‖x i‖ = 1) (F : Factors) :
    -trace F ≤ 2 * ∑ i, ∑ j with i < j, G F x i j := by
  have symm (i j : Index) : G F x i j = G F x j i := by
    unfold G weight gram
    rw [real_inner_comm]
    simp only [mul_comm (F _ _ (i : ℕ))]
  have e (i : Index) :
      ∑ j, G F x i j =
      (∑ j, if i ≠ j then G F x i j else 0) + ∑ d ∈ range 5, gram F i i d := by
    have diag : G F x i i = ∑ d ∈ range 5, gram F i i d := by
      unfold G weight
      rw [real_inner_self_eq_norm_sq, hx i, one_pow]
      exact sum_congr rfl fun d hd => by rw [poly_one (mem_range.mp hd), mul_one]
    rw [← diag, ← add_sum_erase univ (fun j => G F x i j) (mem_univ i),
      ← add_sum_erase univ (fun j => if i ≠ j then G F x i j else 0) (mem_univ i)]
    have he : ∀ j ∈ univ.erase i, (if i ≠ j then G F x i j else 0) = G F x i j :=
      fun j hj => if_pos (ne_of_mem_erase hj).symm
    rw [sum_congr rfl he]
    simp [add_comm]
  have h := all_nonneg x hx F
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,
      CAP.ThreePoint.sum_ne_eq_two_mul_sum_lt (G F x) symm,
      Fin.sum_univ_eq_sum_range (fun i => ∑ d ∈ range 5, gram F i i d) 16] at h
  unfold trace
  linarith

/-- Only one-dimensional inequalities are left after this step. -/
theorem lower (x : Points) (hx : ∀ i, ‖x i‖ = 1) (F : Factors) (C : Index → Index → ℝ)
    (hc : ∀ i j, i < j → C i j ≤ 2^30 * (1 / ‖x i - x j‖) - 2 * G F x i j) :
    (∑ i, ∑ j with i < j, C i j) - trace F ≤ 2^30 * energy x := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ.filter (fun j => i < j)) fun j hj => hc i j (mem_filter.mp hj).2)
  simp only [sum_sub_distrib, ← mul_sum] at h
  unfold energy
  linarith [trace_bound x hx F]
end N16.Zonal
