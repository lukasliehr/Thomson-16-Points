module
public import N16.Triples.Radial.Projection

/-! # Verified bounds for the potential, force and multiplier -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Triples.Radial
open N16.Separation (Expr univariate horner_value)
noncomputable section

private theorem scale_first (z : Zone) :
    (0:ℝ) < first z ∧ ((first z:ℝ))^2 ≤ (2^40)^2 * (2-2*z.point 1) := by
  cases z <;> norm_num [first,Zone.point,Zone.center,Zone.mid,Zone.rad]

private theorem scale_last (z : Zone) :
    (2^40:ℝ)^2 * (2-2*z.point (-1)) < (last z:ℝ)^2 := by
  cases z <;> norm_num [last,Zone.point,Zone.center,Zone.mid,Zone.rad]

private theorem chord_range {z : Zone} {t d : ℝ} (h : z.Contains t)
    (hd : 0 ≤ d) (he : d^2 = 2-2*t) :
    (first z:ℝ) ≤ (2^40:ℝ)*d ∧ (2^40:ℝ)*d < (last z:ℝ) := by
  obtain ⟨hl,hu⟩ := h
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    exact (scale_first z).2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hh : ((2^40:ℝ)*d)^2 < (last z:ℝ)^2 := by
      rw [mul_pow,he]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (scale_last z)
    by_contra! hle
    exact hh.not_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)

private theorem inspected {z : Zone} {f : Fr} {t d : ℝ}
    (h : inspect z f = true) (ht : z.Contains t) (hd : 0 ≤ d) (he : d^2 = 2-2*t) :
    0 ≤ f.val d 0 0 := by
  obtain ⟨l,r⟩ := chord_range ht hd he
  have hh := check_sound h (by decide) d (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using l) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using r)
  exact div_nonneg hh (Nat.cast_nonneg _)

private theorem horner_val (x : Fr) (l : Digits) (d : ℝ) :
    (horner x l).val d 0 0 = univariate (x.val d 0 0) l := by
  induction l with
  | nil => simp [horner,univariate,Fr.val_zero]
  | cons c l ih =>
    cases l with
    | nil =>
      simp [horner,Fr.val_integral,Expr.coeff,Expr.value,univariate]
    | cons b l =>
      rw [horner,Fr.val_add,Fr.val_mul,ih,Fr.val_integral,Expr.coeff,Expr.value,
        Expr.value,Expr.value]
      simp only [univariate]

private theorem chord_val (d : ℝ) : chord.val d 0 0 = d := by
  rw [chord,Fr.val_integral,Expr.value]

private theorem dot_val {d t : ℝ} (he : d^2=2-2*t) : dot.val d 0 0 = t := by
  rw [dot,Fr.val_sub,Fr.val_one,Fr.val_div _ _ _ _ (by decide),Fr.val_sq,chord_val,he]
  push_cast
  ring

private theorem coord_val (z : Zone) {d t : ℝ} (he : d^2=2-2*t) :
    (coordinate z).val d 0 0 = z.norm t := by
  have hr : 0 < z.rad := by cases z <;> decide
  rw [coordinate,Fr.val_div _ _ _ _ hr,Fr.val_sub,Fr.val_mul,Fr.val_nat,dot_val he,
    Fr.val_integral,Expr.coeff,Expr.value,Expr.value,Expr.value,Zone.norm,Zone.center]
  push_cast
  rfl

private theorem term_val (r : Radial) (z : Zone) {d t : ℝ} (he : d^2=2-2*t) :
    (r.termPoly z).val d 0 0 = r.st (z.norm t) := by
  rw [termPoly,Fr.val_div _ _ _ _ (by decide),horner_val,coord_val z he,st]
  push_cast
  norm_num

private theorem series_real (s : Series) (z : Zone) {d t : ℝ} (he : d^2=2-2*t) :
    (seriesPoly s z).val d 0 0 = s.real (z.norm t) := by
  rw [seriesPoly,Fr.val_div _ _ _ _ (Nat.succ_pos _),horner_val,coord_val z he]
  rfl

private theorem term_bound {r : Radial} {z : Zone} {t : ℝ}
    (hl : bound (.plus (.num r.limit) (.horner .u r.terms)) = true)
    (hu : bound (.minus (.num r.limit) (.horner .u r.terms)) = true)
    (ht : z.Contains t) : |r.st (z.norm t)| ≤ (r.limit:ℝ)/2^48 := by
  obtain ⟨u,h1,h2,e⟩ := Zone.parameter ht
  have lo : -1 ≤ z.norm t := by linarith
  have hi : z.norm t ≤ 1 := by linarith
  have a := bound_sound hl _ lo hi
  have b := bound_sound hu _ lo hi
  simp only [Expr.value,horner_value] at a b
  rw [st,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

theorem sound {r s : Radial} {z : Zone} (h : test r s z = true) : Valid r s z := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨hm,hq⟩,hl⟩,hu⟩ := h
  intro t d ht hd he
  have hpos : 0 < d := by
    have := (scale_first z).1.trans_le (chord_range ht hd he).1
    exact pos_of_mul_pos_right this (by positivity)
  refine ⟨?_,?_,term_bound hl hu ht⟩
  · have e := inspected hm ht hd he
    rw [lowPoly,Fr.val_sub,Fr.val_add,Fr.val_one,Fr.val_mul,
      Fr.val_div _ _ _ _ (by decide),Fr.val_add,Fr.val_one,dot_val he,Fr.val_add,
      term_val _ _ he,term_val _ _ he,Fr.val_mul,chord_val,series_real _ _ he] at e
    push_cast at e
    rw [←div_eq_mul_one_div,le_div_iff₀ hpos,mul_comm]
    exact sub_nonneg.mp e
  · intro hn
    obtain ⟨ha,hb⟩ := hq.resolve_left hn
    have a := inspected ha ht hd he
    have b := inspected hb ht hd he
    rw [upperSlope,Fr.val_sub,Fr.val_mul,Fr.val_mul,Fr.val_sq,chord_val,
      Fr.val_add,series_real _ _ he,Fr.val_div _ _ _ _ (by decide),Fr.val_nat,Fr.val_one] at a
    rw [lowerSlope,Fr.val_sub,Fr.val_one,Fr.val_mul,Fr.val_mul,Fr.val_sq,chord_val,
      Fr.val_sub,series_real _ _ he,Fr.val_div _ _ _ _ (by decide),Fr.val_nat] at b
    push_cast at a b
    have hd3 := pow_pos hpos 3
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd3]
      linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ hd3]
      linarith

end
end N16.Triples.Radial
