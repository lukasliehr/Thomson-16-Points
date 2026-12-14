module

public import N16.Separation.BigSound

/-!
# Coefficientwise comparison by signed packing

Adapted from the proof of `CAP.Wsos.kron_zero`. A residual with small
unsigned digits has nonnegative coefficients. Width bounds rule out
borrows, since adding the negative part to those digits is carry-free.
-/

@[expose] public section

namespace N16.Separation.Expr

open MvPolynomial Finset CAP.Wsos
open CAP (packSum packSum_slot packSum_injective slot)

/-- If a signed polynomial has a Kronecker value with small nonnegative
digits, all of its coefficients are nonnegative. -/
theorem kron_positive (P : Params) (hL : LayoutInj P.D P.k1 P.k2) (hk1 : 1 ≤ P.k1) (hk : P.k1 ≤ P.k2)
    (hs : P.k2 * P.D < P.slots) (hW1 : 1 ≤ P.W) {F : Poly} {B : ℕ} (hB : Bd F B P.D)
    (hW : B < 2 ^ (P.W - 1)) (δ : ℕ) (hδ : ev P F = (δ : ℤ))
    (hsmall : ∀ i, slot P.W δ i < 2^(P.W-1)) :
    ∀ m ∈ F.support, 0 ≤ MvPolynomial.coeff m F := by
  classical
  have hdeg : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ P.D := fun m hm => degree_le hB.totalDegree_le hm
  have hpos : ∀ m ∈ F.support, pos P m < P.slots := fun m hm =>
    lt_of_le_of_lt ((pos_le P hk1 hk m).trans (Nat.mul_le_mul_left _ (hdeg m hm))) hs
  set cp : (Fin 3 →₀ ℕ) → ℕ := fun m => (MvPolynomial.coeff m F).toNat with hcp
  set cn : (Fin 3 →₀ ℕ) → ℕ := fun m => (-MvPolynomial.coeff m F).toNat with hcn
  have hc : ∀ m, MvPolynomial.coeff m F = (cp m : ℤ) - cn m := fun m => (Int.toNat_sub_toNat_neg _).symm
  have hcpB : ∀ m, cp m ≤ B := fun m => by
    have h1 := hB.coeff_le m
    exact_mod_cast (toNat_le_abs (MvPolynomial.coeff m F)).trans h1
  have hcnB : ∀ m, cn m ≤ B := fun m => by
    have h1 := hB.coeff_le m
    have h2 := toNat_le_abs (-MvPolynomial.coeff m F)
    rw [abs_neg] at h2
    exact_mod_cast h2.trans h1
  -- a fibre of the layout has at most one element
  have hfib : ∀ (g : (Fin 3 →₀ ℕ) → ℕ), ∀ m₀ ∈ F.support,
      ∑ m ∈ F.support with pos P m = pos P m₀, g m = g m₀ := by
    intro g m₀ hm₀
    refine sum_eq_single_of_mem m₀ (mem_filter.mpr ⟨hm₀, rfl⟩) fun b hb hne => ?_
    exact absurd (eq_of_pos_eq hL (hdeg b (mem_filter.mp hb).1) (hdeg m₀ hm₀) (mem_filter.mp hb).2) hne
  have hfibB : ∀ (g : (Fin 3 →₀ ℕ) → ℕ), (∀ m, g m ≤ B) → ∀ p,
      ∑ m ∈ F.support with pos P m = p, g m < 2 ^ (P.W - 1) := by
    intro g hg p
    by_cases hne : (F.support.filter fun m => pos P m = p).Nonempty
    · obtain ⟨m₀, hm₀⟩ := hne
      have hp : p = pos P m₀ := (mem_filter.mp hm₀).2.symm
      rw [hp, hfib g m₀ (mem_filter.mp hm₀).1]
      exact lt_of_le_of_lt (hg m₀) hW
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact Nat.two_pow_pos _
  set fp : ℕ → ℕ := fun p => ∑ m ∈ F.support with pos P m = p, cp m with hfp
  set fn : ℕ → ℕ := fun p => ∑ m ∈ F.support with pos P m = p, cn m with hfn
  have hev : ev P F = (packSum P.W P.slots fp : ℤ) - packSum P.W P.slots fn := by
    rw [ev_eq, ← sum_eq_packSum P F.support cp hpos, ← sum_eq_packSum P F.support cn hpos]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by rw [hc m]; ring
  have hp := hfibB cp hcpB
  have hn := hfibB cn hcnB
  have htwo := CAP.two_pow_pred hW1
  have hp' : ∀ i, i < P.slots → fp i < 2^P.W := fun i _ => by
    have := hp i
    change (∑ m ∈ F.support with pos P m = i, cp m) < _
    omega
  have hn' : ∀ i, i < P.slots → slot P.W δ i + fn i < 2^P.W := fun i _ => by
    have hh := hn i
    have := hsmall i
    change slot P.W δ i + (∑ m ∈ F.support with pos P m = i, cn m) < _
    omega
  have hsum : δ + packSum P.W P.slots fn = packSum P.W P.slots fp := by
    have := hev.symm.trans hδ
    omega
  have hlt : δ < 2^(P.W * P.slots) := by
    have := CAP.packSum_lt P.W P.slots fp hp'
    omega
  have hpack : packSum P.W P.slots (fun j => slot P.W δ j + fn j) = packSum P.W P.slots fp := by
    rw [CAP.packSum_add, packSum_slot _ _ _ hlt, hsum]
  intro m hm
  have h1 := packSum_injective P.W P.slots _ _ hn' hp' hpack (pos P m) (hpos m hm)
  rw [hfp, hfn] at h1
  simp only at h1
  rw [hfib cp m hm, hfib cn m hm] at h1
  have := hc m
  omega

private theorem slot_bound {p n w m : ℕ} (hw : 1 ≤ w)
    (h : CAP.UniPos.geTest w m p n = true) (hδ : p-n < 2^(w*m)) :
    n ≤ p ∧ ∀ j, slot w (p-n) j < 2^(w-1) := by
  unfold CAP.UniPos.geTest at h
  rw [Bool.and_eq_true] at h
  have he : p-n+n=p := Nat.eq_of_beq_eq_true h.1
  have hm : (p-n) &&& ((1 <<< w - 1 <<< (w-1)) * CAP.ones w m) = 0 :=
    Nat.eq_of_beq_eq_true h.2
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, CAP.ones_eq w m hw, ← packSum_slot w m _ hδ] at hm
  refine ⟨by omega, fun j => ?_⟩
  by_cases hj : j < m
  · exact CAP.slots_lt_of_and_hi w (w-1) m _ (Nat.sub_le _ _)
      (fun i _ => CAP.slot_lt w (p-n) i) hm j hj
  · have hlt : p-n < 2^(w*j) := hδ.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (not_lt.mp hj)))
    rw [CAP.slot_eq, Nat.div_eq_of_lt hlt, Nat.zero_mod]
    exact Nat.two_pow_pos _

theorem ge_sound {w m : ℕ} {e : Expr} (he : e.ge w m = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ e.value x y z := by
  simp only [ge, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft,
    Nat.sub_eq] at he
  obtain ⟨⟨⟨⟨hw,hd⟩,hb⟩,hlt⟩,hg⟩ := he
  obtain ⟨hpn,hsmall⟩ := slot_bound hw hg hlt
  have hcode : ev (wide w) e.poly = ((e.pack w).1 - (e.pack w).2 : ℕ) := by
    rw [encoded_wide, Nat.cast_sub hpn]
  have hcoef := kron_positive (wide w) (wide_layout w)
    (by change 1 ≤ 51; decide) (by change 51 ≤ 2601; decide)
    (by change 2601*50 < 130051; decide) hw (e.bounded.mono le_rfl hd) hb _ hcode hsmall
  rw [← poly_value]
  change 0 ≤ eval₂ (Int.castRingHom ℝ) ![x,y,z] e.poly
  rw [eval₂_eq']
  refine sum_nonneg fun i hi => mul_nonneg ?_ (prod_nonneg fun j _ => pow_nonneg ?_ _)
  · change (0:ℝ) ≤ ((MvPolynomial.coeff i e.poly : ℤ) : ℝ)
    exact_mod_cast hcoef i hi
  · fin_cases j <;> simp [hx,hy,hz]

end N16.Separation.Expr
