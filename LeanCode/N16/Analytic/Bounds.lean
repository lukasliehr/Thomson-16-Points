module

public import N16.Analytic.Main

/-! # Unconditional bounds on the global Thomson minimum -/

@[expose] public section
namespace N16

open Separation
theorem lower_bound {x : Family} (hx : Valid x) :
    9281959992 / 10^8 ≤ energy x := by
  by_contra! h
  have hh : ∀ i j : Fin 16, i ≠ j → inner ℝ (x i) (x j) < -1 := by
    refine lp_top hx.1 hx.2 (H := fun t => univariate t coeffs / denom)
      (h0 := (low : ℝ) / denom) (c := 0) (T0 := -1) (Et := energy x)
      (expansion_psd hx.1 denom expansionOK) minorant
      (fun t h₁ h₂ => by simpa using minorant t h₁ h₂) ?_ le_rfl
    norm_num [coeffs, univariate, low, denom]
    linarith
  have h₀ := hh 0 1 (by decide)
  have he : ‖x 0 + x 1‖ ^ 2 = 1 + 2 * inner ℝ (x 0) (x 1) + 1 := by
    rw [norm_add_sq_real, hx.1, hx.1]
    ring
  linarith [sq_nonneg ‖x 0 + x 1‖]

theorem global_bounds :
    ∃ x : Family, Minimum x ∧ 9281959992 / 10^8 ≤ energy x ∧
        energy x ≤ 929116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437647 / 10 ^ 100 ∧
        ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 4/5 := by
  obtain ⟨x,h⟩ := exists_global
  exact ⟨x,h,lower_bound h.1, (h.2 _ ⟨Upper.separation.unit, Upper.separation.inj⟩).trans Upper.upper, h.separation⟩
end N16
