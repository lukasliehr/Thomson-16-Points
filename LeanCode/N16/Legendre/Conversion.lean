module

public import N16.Legendre.Kernel
public import N16.Legendre.Weighted

/-!
# Monomial coefficients of the packed sum of Legendre matrices

The monomial table is integer after multiplication by 8192.
The two natural subtractions give exactly the signed coefficient.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
@[expose] public section

namespace N16.Legendre
open Finset CAP.Wsos

private theorem coeff_eq (p n : ℕ → ℕ) (t : ℝ) :
    ∑ j ∈ range 13, ((coeff p n j : ℝ)-coeff n p j)*t^j =
      8192 * ∑ k ∈ range 12, ((p k : ℝ)-n k)*P (k+1) t := by
  have he : ∀ k ∈ range 12, ((p k : ℝ)-n k)*P (k+1) t =
      ((p k : ℝ)-n k)*(Separation.univariate t (basis (k+1))/denom) := by
    intro k hk
    rw [basis_eq _ (by have := mem_range.mp hk; omega)]
  rw [sum_congr rfl he]
  norm_num [sum_range_succ, coeff, basis, denom, Nat.add_eq, Nat.mul_eq, Separation.univariate]
  ring

private theorem split_sign (a b : ℕ) :
    ((Nat.sub a b : ℕ) : ℝ) - ((Nat.sub b a : ℕ) : ℝ) = (a:ℝ) - b := by
  rw [sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (show a - b + b = a + (b-a) by omega)

/-- Unscaled real Gram entry for block k, used with degree k+1. -/
noncomputable def entry (z : Blocks) (a b k : ℕ) : ℝ :=
  (digit z a b k:ℝ) - bias z

/-- The table used by the integer checker agrees with the normalized
Legendre expansion, including its constant coefficient. -/
theorem coefficient_identity (z : Blocks) (a b : ℕ) (t : ℝ) :
    ∑ l ∈ range 13, ((pos z a b l : ℝ)-neg z a b l)*t^l =
      8192*∑ k ∈ range 12, entry z a b k * P (k+1) t := by
  simp only [pos, neg, split_sign]
  exact coeff_eq _ _ _

theorem entry_eq {z : Blocks} {q a b k : ℕ} (h : ok z q = true)
    (ha : a < q) (hb : b < q) (hk : k < 12) :
    entry z a b k = ((z.atIndex k).cols.map fun v =>
      (sdig z.rb v a:ℝ) * (sdig z.rb v b:ℝ)).sum := by
  unfold ok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  have hq : z.q = q := h.1.1
  have hg := gramOk_holds ((allN_iff _ _).mp h.2 k hk)
  have he := hg a b (by simpa [Blocks.params,hq]) (by simpa [Blocks.params,hq])
  have he' := congrArg (fun r : ℤ => (r:ℝ)) he
  simp only [Blocks.params, Nat.zero_add, mul_one] at he'
  unfold entry digit bias
  rw [shl_one]
  change ((CAP.slot z.wG (z.atIndex k).gram (a+z.q*b) : ℕ):ℝ) -
    ((2 ^ (z.wG-1) : ℕ):ℝ) = _
  unfold sdig at he' ⊢
  push_cast at he' ⊢
  simp only [List.map_map,Function.comp_def] at he'
  push_cast at he'
  exact he'

end N16.Legendre
