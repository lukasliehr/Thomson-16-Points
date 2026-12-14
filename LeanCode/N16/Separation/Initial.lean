module

public import N16.Separation.LP
public import N16.Separation.Positive
public import Certificates.Separation.Expansion

/-!
# Unconditional separation at inner product 4/5 for sixteen charges

The polynomial and surplus are the exact rational data of
`reduction/degree/initial.py`. The two sign witnesses work on [-1,1)
and [4/5,1), respectively. No stationarity assumption is used.
-/

@[expose] public section

namespace N16.Separation

open Finset CAP.UniPos

private def digits (f : ℕ → ℤ) (n : ℕ) :=
  (List.range n).map fun i => ((f i).toNat, (-(f i)).toNat)

private theorem monomial_sum (f : ℕ → ℤ) (n : ℕ) (t : ℝ) :
    (∑ i ∈ range n, (f i : ℝ) * t ^ i) = univariate t (digits f n) := by
  induction n generalizing f with
  | zero => simp [digits, univariate]
  | succ n ih =>
    have e : digits f (n+1) =
        ((f 0).toNat, (-(f 0)).toNat) :: digits (fun i => f (i+1)) n := by
      simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have d : ((f 0).toNat : ℝ) - ((-(f 0)).toNat : ℝ) = (f 0 : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (f 0)
    rw [e, univariate, d, ← ih, sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, pow_succ, mul_assoc, mul_comm, add_comm]

/-- The non-shifted minorant, scaled to integral coefficients. -/
theorem identity_base (t : ℝ) : hEval pp hp t = univariate t coeffs := by
  have h : digits (coefZ pp hp) (2 * pp.D + 1) = coeffs := by decide +kernel
  rw [hEval, monomial_sum, h]

/-- Increasing the constant coefficient by the marked-pair surplus. -/
theorem identity_marked (t : ℝ) :
    hEval pp hpPlus t = univariate t coeffs + (gap : ℝ) := by
  have h : digits (coefZ pp hpPlus) (2 * pp.D + 1) =
      (37962199224909824 + gap, 0) :: coeffs.tail := by decide +kernel
  have h' : coeffs = (37962199224909824, 0) :: coeffs.tail := rfl
  rw [hEval, monomial_sum, h]
  conv_rhs => rw [h']
  simp only [univariate]
  push_cast
  ring

private theorem scale_down {v w : ℝ} (h : v ≤ (denom : ℝ) / w) :
    v / (denom : ℝ) ≤ 1 / w := by
  rw [div_le_iff₀ (by norm_num [denom] : (0 : ℝ) < denom)]
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact h

theorem minorant (t : ℝ) (hl : -1 ≤ t) (ht : t < 1) :
    univariate t coeffs / denom ≤ 1 / Real.sqrt (2 - 2*t) := by
  rw [← identity_base]
  exact scale_down (check_sound _ _ _ _ minorantOK t hl ht)

theorem marked (t : ℝ) (hl : 4/5 ≤ t) (ht : t < 1) :
    univariate t coeffs / denom + (gap : ℝ) / denom ≤ 1 / Real.sqrt (2 - 2*t) := by
  have h₀ : (0 : ℝ) < 2 ^ pp.s * (1-t) := mul_pos (by positivity) (by linarith)
  have h₁ : (2 : ℝ) ^ pp.s * (1-t) ≤ start := by
    norm_num [pp, start]
    linarith
  obtain ⟨l,r,h,hr,hl'⟩ := cutsGo_cover pp hpPlus denom shortCuts start markedOK _ h₀ h₁
  have hb := interval_bound _ _ _ _ _ (by decide : 1 ≤ pp.V) h t hr hl'
  rw [← add_div, ← identity_marked]
  exact scale_down (le_div_sqrt (by linarith) (Nat.cast_nonneg denom) hb)

/-- **Initial separation.** All distinct inner products are strictly below
4/5 throughout the stated Coulomb energy sublevel on the unit sphere. -/
theorem initial {x : Fin 16 → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x)
    (hE : N11.Circ.energy x ≤ 92911655303 / 10^9) :
    ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 4/5 := by
  refine N16.Separation.lp_top hx hinj (H := fun t => univariate t coeffs / denom)
    (h0 := (low : ℝ) / denom) (c := (gap : ℝ) / denom)
    (expansion_psd hx denom expansionOK) minorant marked ?_ hE
  norm_num [coeffs, univariate, low, denom, gap]

end N16.Separation

/-- info: 'N16.Separation.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Separation.initial
