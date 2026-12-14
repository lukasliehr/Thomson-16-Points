module

public import N16.Legendre.Data
public import N16.Separation.Positive

/-!
# Positivity of Legendre matrices with arbitrary real row weights

Link the scaled coefficient lists to the CAP recurrence. Check an
addition formula for each list and apply the circle kernel lemma to
each of its features, multiplying point weights by the radial feature.
-/

@[expose] public section

namespace N16.Legendre

open Finset CAP.Wsos N11.Circ
open N16.Separation (Feature univariate Expr)
open scoped RealInnerProductSpace

/-- Legendre degree k, normalized to take value 1 at t = 1. -/
noncomputable def P (k : ℕ) (t : ℝ) : ℝ := qV t 1 k / (Nat.factorial k : ℝ)

theorem P_step (n : ℕ) (t : ℝ) :
    ((n:ℝ)+2) * P (n+2) t =
      (2*(n:ℝ)+3)*t*P (n+1) t - ((n:ℝ)+1)*P n t := by
  have h : qV t 1 (n+2) =
      ((2*(n+1)+1:ℕ):ℝ)*t*qV t 1 (n+1) - (((n+1)*(n+1):ℕ):ℝ)*1*qV t 1 n := rfl
  unfold P
  rw [h, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (0:ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp
  ring

@[simp] theorem P_one (k : ℕ) : P k 1 = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [P,qV,qPair]
  | one => norm_num [P,qV,qPair]
  | more n h₁ h₂ =>
    have e := P_step n 1
    rw [h₁,h₂] at e
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    linarith

theorem basis_eq (k : ℕ) (hk : k ≤ 16) (t : ℝ) :
    univariate t (basis k) / denom = P k t := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [P,qV,qPair,univariate,basis,denom]
  | one => norm_num [P,qV,qPair,univariate,basis,denom]
  | more n h₁ h₂ =>
    have hh := List.all_eq_true.mp recurrence_ok n (List.mem_range.mpr (by omega))
    have hz := Expr.check_sound hh 0 0 t
    simp only [polyForm,Expr.value,Separation.horner_value] at hz
    push_cast at hz
    have hu := congrArg (fun a : ℝ => a / (denom:ℝ)) hz
    simp only [sub_div, mul_div_assoc, h₁ (by omega),h₂ (by omega),zero_div] at hu
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    rw [P_step]
    linarith only [hu]

abbrev Point := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι]

theorem term_nonneg (x : ι → Point) (hx : ∀ i, ‖x i‖ = 1)
    (α : ι → ℝ) (τ : LTerm) :
    0 ≤ ∑ i, ∑ j, α i * α j * τ.val (x i 2) (x j 2) ⟪x i, x j⟫ := by
  let β := fun i => α i * τ.g (x i 2)
  have he (i j : ι) :
      α i * α j * τ.val (x i 2) (x j 2) ⟪x i, x j⟫ =
      (τ.wn:ℝ) / τ.wd * (β i*β j*qV2 (x i 0*x j 0 + x i 1*x j 1)
        ((x i 0^2+x i 1^2)*(x j 0^2+x j 1^2)) τ.m) := by
    have hw (a : ι) : 1 - x a 2 ^ 2 = x a 0 ^ 2 + x a 1 ^ 2 := by
      linarith [norm_coords (hx a)]
    have ha : ⟪x i, x j⟫ - x i 2*x j 2 = x i 0*x j 0 + x i 1*x j 1 := by
      rw [inner_coords]
      ring
    rw [LTerm.val,ha,hw,hw,circ_eq]
    unfold β
    ring
  simp only [he, ← mul_sum]
  exact mul_nonneg (by positivity) (qV2_quad_nonneg τ.m β (fun i => x i 0) (fun i => x i 1))

/-- Addition formula with the real projection coordinates implicit. -/
theorem addition (k : ℕ) (hk : k ≤ 16) (u v t : ℝ) :
    P k t = (((modes k).map (Feature.term denom)).map fun τ => τ.val u v t).sum := by
  have h := List.all_eq_true.mp modes_ok k (List.mem_range.mpr (by omega))
  have hz := Expr.check_sound h u v t
  rw [Separation.difference,Expr.value,Expr.value,Separation.horner_value,
    Expr.value,Expr.value,Nat.cast_zero,sub_zero] at hz
  rw [← basis_eq k hk,sub_eq_zero.mp hz,Separation.expansion_value]

/-- Positivity for an arbitrary finite collection of points and weights. -/
theorem weighted (x : ι → Point) (hx : ∀ i, ‖x i‖ = 1)
    (α : ι → ℝ) (k : ℕ) (hk : k ≤ 16) :
    0 ≤ ∑ i, ∑ j, α i * α j * P k ⟪x i,x j⟫ := by
  let L := (modes k).map (Feature.term denom)
  have h : ∀ l : List LTerm, 0 ≤ ∑ i, ∑ j,
      α i * α j * (l.map fun τ => τ.val (x i 2) (x j 2) ⟪x i,x j⟫).sum := by
    intro l
    induction l with
    | nil => simp
    | cons τ l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
      exact add_nonneg (term_nonneg x hx α τ) ih
  have e (i j : ι) : P k ⟪x i,x j⟫ =
      (L.map fun τ => τ.val (x i 2) (x j 2) ⟪x i,x j⟫).sum :=
    addition k hk _ _ _
  simp only [e]
  exact h L

/-- Positivity after using the class of a point as row of the Gram factor. -/
theorem colored (x : ι → Point) (hx : ∀ i, ‖x i‖ = 1)
    (cls : ι → ℕ) (F : ℕ → ℕ → ℝ) (r k : ℕ) (hk : k ≤ 16) :
    0 ≤ ∑ i, ∑ j, (∑ u ∈ range r, F u (cls i) * F u (cls j)) * P k ⟪x i,x j⟫ := by
  simp only [sum_mul]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_nonneg fun u _ => ?_
  exact weighted x hx (fun i => F u (cls i)) k hk

end N16.Legendre
