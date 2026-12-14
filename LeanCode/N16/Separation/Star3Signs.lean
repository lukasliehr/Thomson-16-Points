module
public import N16.Separation.Star3Kernel
public import N16.Typed.Sound

/-!
# The degree-24 pair minorants

Adapted from the univariate bridge for the ordinary typed certificates.
All Legendre terms have degree at most twelve. Their higher coefficients
vanish identically, even when the remaining polynomial has degree 24.
-/
@[expose] public section
namespace N16.Separation.Star3
open Finset CAP CAP.Wsos N11.Circ
open N16.Typed (padded link signParams zpoly Minorant adjusted adjusted_gt_fin target_value targetOk)

private theorem padded_sum (w d h : ℕ) (hd : d ≤ 24) (t : ℝ) :
    spolyV w (1 : ℝ) t d h =
      ∑ j ∈ range 25, ((padded w d h j : ℝ) - 2 ^ (w-1)) * t ^ j := by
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

private theorem zpoly_long (z : Legendre.Blocks) (a b : ℕ) (t : ℝ) :
    zpoly z a b t = ∑ l ∈ range 25,
      ((Legendre.pos z a b l : ℝ) - Legendre.neg z a b l) * t ^ l := by
  refine sum_subset (range_mono (by decide)) fun j _ hj => ?_
  have h : 13 ≤ j := le_of_not_gt (fun e => hj (mem_range.mpr e))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,Nat.add_comm]
  change ((0:ℕ) - ((0:ℕ):ℝ)) * t^(k+13) = 0
  simp

theorem sign_sound {P : Params} {sP H a b : ℕ} {I : Ival} {S : Sign2} {z : Legendre.Blocks}
    (h : signOk P sP H I z a b S = true)
    (t : ℝ) (h1 : I.lo ≤ t) (h2 : t ≤ I.hi) (ht : t < 1) :
    spolyV P.wP (1 : ℝ) t P.D H / 2^sP + zpoly z a b t / 2^sP ≤ 1 / Real.sqrt (2 - 2*t) := by
  simp only [signOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hd,h12⟩,hp⟩,hlink⟩,hs⟩ := h
  have hD : 2 ≤ (signParams P S).D := by change 2 ≤ 2*S.pp.D; omega
  have hy := signOk2_sound hD hs t h1 h2 ht
  rw [penZero_val hp, add_zero] at hy
  have eq : spolyV S.pp.W (1:ℝ) t (2*S.pp.D) S.Hp =
      spolyV P.wP (1:ℝ) t P.D H + zpoly z a b t := by
    rw [padded_sum _ _ _ (by omega), padded_sum _ _ _ (by omega), zpoly_long, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [link_real ((allN_iff _ _).mp hlink j (mem_range.mp hj)), add_mul]
  rw [← add_div, ← eq]
  exact hy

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

theorem recover_energy {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq : ℕ}
    {z : Legendre.Blocks} {sg : ℕ → ℕ → Sign2} {c : Fin 16 → ℕ} {x : Family}
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true) (hS : InSource2 P.q C Dm c x)
    (hz : Legendre.ok z P.q = true) :
    U₀ < N16.energy x := by
  have hl : -(Legendre.traceCost z P.q C.n : ℝ) ≤
       ∑ i, ∑ j : Fin 16 with i < j,
        zpoly z (min (c i) (c j)) (max (c i) (c j)) (inner ℝ (x i) (x j)) :=
    Legendre.lower hz x hS.unit c C.n hS.lab.lt hS.lab.card
  have h := adjusted_gt_fin H hdom (signs_sound hs) hb hS
  have he : (∑ i, ∑ j : Fin 16 with i < j,
      adjusted sP z (c i) (c j) (inner ℝ (x i) (x j))) =
      N16.energy x - (∑ i, ∑ j : Fin 16 with i < j,
        zpoly z (min (c i) (c j)) (max (c i) (c j)) (inner ℝ (x i) (x j))) / 2^sP := by
    unfold N16.energy
    rw [Finset.sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [adjusted, one_div_dist (hS.unit i) (hS.unit j)]
  rw [he, target_value ht] at h
  have hd := div_le_div_of_nonneg_right hl (show (0:ℝ) ≤ 2^sP by positivity)
  rw [neg_div] at hd
  linarith

end N16.Separation.Star3
