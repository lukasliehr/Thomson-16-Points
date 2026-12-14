module
public import N16.Typed.Kernel
public import N11.ParallelResearch1.Circ.Energy
/-!
# Linking the full univariate minorant to the three-point polynomial

Zero padding permits an independent choice of the degree in the
univariate check. Equality of thirteen integer coefficients ensures the
full polynomial already includes the off-diagonal Legendre contribution.
-/
@[expose] public section
namespace N16.Typed
open Finset CAP CAP.Wsos N11.Circ

noncomputable def zpoly (z : Legendre.Blocks) (a b : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ range 13, ((Legendre.pos z a b l : ℝ) - Legendre.neg z a b l) * t ^ l

private theorem padded_sum (w d h : ℕ) (hd : d ≤ 12) (t : ℝ) :
    spolyV w (1 : ℝ) t d h =
      ∑ j ∈ range 13, ((padded w d h j : ℝ) - 2 ^ (w-1)) * t ^ j := by
  unfold spolyV
  trans ∑ j ∈ range (d+1), ((padded w d h j : ℝ) - 2 ^ (w-1)) * t ^ j
  · refine sum_congr rfl fun j hj => ?_
    have le : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    unfold padded hpow sdig
    rw [Nat.ble_eq_true_of_le le, one_pow, one_mul]
    simp
  · refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    have gt : Nat.ble j d = false := by
      rw [Bool.eq_false_iff]
      intro eq
      rw [Nat.ble_eq] at eq
      simp only [mem_range] at hj
      omega
    unfold padded
    rw [gt]
    change (((Nat.shiftLeft 1 (w-1) : ℕ) : ℝ) - 2 ^ (w-1)) * t ^ j = 0
    rw [shl_one]
    simp

private theorem link_real {P : Params} {H a b j : ℕ} {S : Sign2} {z : Legendre.Blocks}
    (h : link P H z a b S j = true) :
    (padded S.pp.W (2*S.pp.D) S.Hp j : ℝ) - 2^(S.pp.W-1)
      = ((padded P.wP P.D H j : ℝ) - 2^(P.wP-1)) +
        ((Legendre.pos z a b j : ℝ) - Legendre.neg z a b j) := by
  have he := Nat.eq_of_beq_eq_true h
  rw [shl_one, shl_one] at he
  have he' : padded S.pp.W (2*S.pp.D) S.Hp j + 2^(P.wP-1) + Legendre.neg z a b j
      = padded P.wP P.D H j + 2^(S.pp.W-1) + Legendre.pos z a b j := he
  have hr : (padded S.pp.W (2*S.pp.D) S.Hp j : ℝ) + 2^(P.wP-1) + Legendre.neg z a b j
      = padded P.wP P.D H j + (2:ℝ)^(S.pp.W-1) + Legendre.pos z a b j := by
    exact_mod_cast he'
  linarith

theorem sign_sound {P : Params} {sP H a b : ℕ} {I : Ival} {S : Sign2} {z : Legendre.Blocks}
    (h : signOk P sP H I z a b S = true)
    (t : ℝ) (h1 : I.lo ≤ t) (h2 : t ≤ I.hi) (ht : t < 1) :
    spolyV P.wP (1 : ℝ) t P.D H / 2^sP + zpoly z a b t / 2^sP ≤ 1 / Real.sqrt (2 - 2*t) := by
  simp only [signOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,h1d⟩,h6⟩,hp⟩,hlink⟩,hs⟩ := h
  have hD : 2 ≤ (signParams P S).D := by change 2 ≤ 2*S.pp.D; omega
  have hy := signOk2_sound hD hs t h1 h2 ht
  rw [penZero_val hp, add_zero] at hy
  have eq : spolyV S.pp.W (1:ℝ) t (2*S.pp.D) S.Hp =
      spolyV P.wP (1:ℝ) t P.D H + zpoly z a b t := by
    rw [padded_sum _ _ _ (by omega), padded_sum _ _ _ hd, zpoly, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [link_real ((allN_iff _ _).mp hlink j (mem_range.mp hj)), add_mul]
  rw [← add_div, ← eq]
  exact hy

def Minorant (P : Params) (C : Cert) (Dm : Dom) (z : Legendre.Blocks) (sP : ℕ) : Prop :=
  ∀ a < P.q, ∀ b < P.q, a ≤ b → 0 < pcnt C a b → ∀ t : ℝ, (Dm.iv a b).lo ≤ t → t ≤ (Dm.iv a b).hi → t < 1 →
    spolyV P.wP (1 : ℝ) t P.D (C.H a b) / 2^sP + zpoly z a b t / 2^sP ≤ 1 / Real.sqrt (2 - 2*t)

theorem signs_sound {P : Params} {C : Cert} {Dm : Dom} {sP : ℕ} {z : Legendre.Blocks}
    {sg : ℕ → ℕ → Sign2} (h : signsOk P C Dm z sP sg = true) : Minorant P C Dm z sP := by
  intro a ha b hb hab hp t h1 h2 ht
  have e := (all2N_iff _ _).mp h a ha b hb
  rw [Bool.or_eq_true, Bool.or_eq_true] at e
  rcases e with (hlt | he) | hs
  · rw [Nat.blt_eq] at hlt
    omega
  · exact absurd (Nat.eq_of_beq_eq_true he) hp.ne'
  · exact sign_sound hs t h1 h2 ht

end N16.Typed
