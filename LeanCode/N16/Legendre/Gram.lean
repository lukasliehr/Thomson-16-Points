module

public import N16.Legendre.Conversion

/-!
# Class-weighted zonal lower bound

The entire input consists of integer Gram factors and their checked
products. The trace is taken with the true multiplicities of the classes.
No common normalization of the factors is needed at this stage.
-/

set_option maxHeartbeats 800000
@[expose] public section

namespace N16.Legendre

open Finset CAP.Wsos
open scoped RealInnerProductSpace

/-- Value of the unscaled Gram expansion. -/
noncomputable def kernel (z : Blocks) (a b : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range 12, entry z a b k * P (k+1) t

variable {z : Blocks} {q : ℕ}

theorem symmetric (h : ok z q = true) {a b : ℕ} (ha : a < q) (hb : b < q) (t : ℝ) :
    kernel z a b t = kernel z b a t := by
  refine sum_congr rfl fun k hk => ?_
  rw [entry_eq h ha hb (mem_range.mp hk), entry_eq h hb ha (mem_range.mp hk)]
  simp only [mul_comm (sdig z.rb _ a : ℝ)]

theorem diag_nonneg (h : ok z q = true) {a k : ℕ} (ha : a < q) (hk : k < 12) :
    0 ≤ entry z a a k := by
  rw [entry_eq h ha ha hk]
  apply List.sum_nonneg
  intro y hy
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  exact mul_self_nonneg _

theorem diag_value (h : ok z q = true) {a : ℕ} (ha : a < q) :
    ((sumN (fun k => Nat.sub (digit z a a k) (bias z)) 12 : ℕ):ℝ) = kernel z a a 1 := by
  rw [sumN_eq, Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have h₀ : (bias z : ℝ) ≤ digit z a a k := sub_nonneg.mp (diag_nonneg h ha (mem_range.mp hk))
  have h₁ : bias z ≤ digit z a a k := by exact_mod_cast h₀
  rw [P_one, mul_one]
  exact Nat.cast_sub h₁

variable {N : ℕ}

theorem class_trace (h : ok z q = true) (c : Fin N → ℕ) (n : ℕ → ℕ)
    (hc : ∀ i, c i < q)
    (hn : ∀ a, a < q → (univ.filter (fun i => c i = a)).card = n a) :
    (traceCost z q n : ℝ) = 4096 * ∑ i, kernel z (c i) (c i) 1 := by
  unfold traceCost
  rw [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, sumN_eq, Nat.cast_sum]
  rw [← sum_fiberwise_of_maps_to (g := c) (t := range q) (fun i _ => mem_range.mpr (hc i))]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have e : ∀ i ∈ univ.filter (fun i => c i = a), kernel z (c i) (c i) 1 = kernel z a a 1 :=
    fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, hn a (mem_range.mp ha),
    Nat.mul_eq, Nat.cast_mul, diag_value h (mem_range.mp ha)]

theorem psd (h : ok z q = true) (x : Fin N → Point) (hx : ∀ i, ‖x i‖ = 1)
    (c : Fin N → ℕ) (hc : ∀ i, c i < q) :
    0 ≤ ∑ i, ∑ j, kernel z (c i) (c j) ⟪x i, x j⟫ := by
  unfold kernel
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_nonneg fun k hk => ?_
  have h' : ∀ cols : List ℕ, 0 ≤ ∑ i, ∑ j,
      (cols.map fun v => (sdig z.rb v (c i):ℝ)*(sdig z.rb v (c j):ℝ)).sum *
        P (k+1) ⟪x i,x j⟫ := by
    intro cols
    induction cols with
    | nil => simp
    | cons v cols ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
      exact add_nonneg (weighted x hx (fun i => (sdig z.rb v (c i):ℝ)) _
        (by have := mem_range.mp hk; omega)) ih
  simp only [entry_eq h (hc _) (hc _) (mem_range.mp hk)]
  exact h' _

/-- A bound for the unscaled class factors, counting each unordered pair once. -/
theorem lower (h : ok z q = true) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) (c : Fin N → ℕ) (n : ℕ → ℕ)
    (hc : ∀ i, c i < q)
    (hn : ∀ a, a < q → (univ.filter (fun i => c i = a)).card = n a) :
    -(traceCost z q n : ℝ) ≤ ∑ i, ∑ j : Fin N with i < j, ∑ l ∈ range 13,
      ((pos z (min (c i) (c j)) (max (c i) (c j)) l : ℝ) -
        neg z (min (c i) (c j)) (max (c i) (c j)) l) *
        (inner ℝ (x i) (x j)) ^ l := by
  let G (i j : Fin N) := kernel z (c i) (c j) ⟪x i,x j⟫
  have he (i j : Fin N) :
      kernel z (min (c i) (c j)) (max (c i) (c j)) ⟪x i,x j⟫ = G i j := by
    rcases le_total (c i) (c j) with e | e
    · rw [min_eq_left e,max_eq_right e]
    · rw [min_eq_right e,max_eq_left e]
      exact symmetric h (hc j) (hc i) _
  have hs (i j : Fin N) : G i j = G j i := by
    unfold G
    rw [real_inner_comm]
    exact symmetric h (hc i) (hc j) _
  have hg (i : Fin N) : G i i = kernel z (c i) (c i) 1 := by
    unfold G
    rw [real_inner_self_eq_norm_sq,hx i,one_pow]
  have hsplit (i : Fin N) :
      ∑ j, G i j = (∑ j, if i ≠ j then G i j else 0) + kernel z (c i) (c i) 1 := by
    rw [← hg, ← add_sum_erase univ (G i) (mem_univ i),
      ← add_sum_erase univ (fun j => if i ≠ j then G i j else 0) (mem_univ i)]
    have he' : ∀ j ∈ univ.erase i, (if i ≠ j then G i j else 0) = G i j :=
      fun j hj => if_pos (ne_of_mem_erase hj).symm
    rw [sum_congr rfl he']
    simp [add_comm]
  have hg' : 0 ≤ ∑ i, ∑ j, G i j := psd h x hx c hc
  rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib,
      CAP.ThreePoint.sum_ne_eq_two_mul_sum_lt G hs] at hg'
  rw [class_trace h c n hc hn]
  have rel (i j : Fin N) : (∑ l ∈ range 13, ((pos z (min (c i) (c j)) (max (c i) (c j)) l : ℝ) -
      neg z (min (c i) (c j)) (max (c i) (c j)) l) * (inner ℝ (x i) (x j)) ^ l) =
      8192*G i j := (coefficient_identity _ _ _ _).trans (congrArg (fun y : ℝ => 8192*y) (he i j))
  simp only [rel, ← mul_sum]
  linarith

end N16.Legendre

/-- info: 'N16.Legendre.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Legendre.lower
