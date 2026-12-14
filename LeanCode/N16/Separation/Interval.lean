module

public import N16.Separation.FastSound
public import N16.Separation.Criterion

/-!
# From checked Bernstein layers to a marked-pair exclusion

Only the shift in the marked-pair product needs a closed left endpoint.
Right endpoints are strict, so every point admits a finite projective
coordinate in the applicable decoding.
-/

@[expose] public section

namespace N16.Separation

def Span.contains (s : Span) (t : ℝ) : Prop :=
  signed s.l ≤ s.den * t ∧ s.den * t < signed s.h

private theorem row_ignores_t (x y t : ℝ) (cs : List (ℕ × Signed)) :
    (Expr.row (Expr.plain .u) cs).value x y t = (Expr.row (Expr.plain .u) cs).value x 0 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [Expr.row, Expr.value, Expr.value, ih]
    simp only [Expr.row, Expr.value, Expr.coeff, Expr.plain, Expr.power_value]

private theorem matrix_ignores_t (x y t : ℝ) (rs : List Row) :
    (Expr.matrix (Expr.plain .u) (Expr.plain .v) rs).value x y t =
    (Expr.matrix (Expr.plain .u) (Expr.plain .v) rs).value x y 0 := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [Expr.matrix,Expr.value,Expr.value,ih,Expr.value,Expr.value,
      row_ignores_t x y t, row_ignores_t x y 0]
    simp only [Expr.plain,Expr.power_value,Expr.value]

theorem assemble_pos {x y : Window} {s : Span} {r q t : ℝ}
    (hx : x.covers r) (hy : y.covers q) (ht : s.contains t)
    {ls : List Slice} (h : ls.all (Fast.ok x y) = true) (hh : ls ≠ []) :
    0 < (Expr.assemble s ls).value r q t := by
  have ha : 0 ≤ (Expr.lower s).value r q t := by
    simpa only [Expr.lower,Expr.coeff,Expr.value,signed] using sub_nonneg.mpr ht.1
  have hb : 0 < (Expr.upper s).value r q t := by
    simpa only [Expr.upper,Expr.coeff,Expr.value,signed] using sub_pos.mpr ht.2
  induction ls with
  | nil => exact False.elim (hh rfl)
  | cons l ls ih =>
    rw [List.all_cons,Bool.and_eq_true,← Fast.ok_eq] at h
    obtain ⟨hl,htail⟩ := h
    rw [Slice.ok,Bool.and_eq_true] at hl
    have hm := tree_sound hl.1 l.tree hx hy hl.2
    rw [Expr.assemble, Expr.value, Expr.value, Expr.value, Expr.power_value, matrix_ignores_t]
    refine add_pos_of_pos_of_nonneg (mul_pos (pow_pos hb _) hm) (mul_nonneg ha ?_)
    by_cases hls : ls = []
    · simp [hls,Expr.assemble,Expr.value]
    exact (ih htail hls).le

theorem residual_pos {p : PairData} {x y : Window} {s : Span} {ls : List Slice} {w n : ℕ}
    (hscale : 0 < s.scale) (hid : Fast.identity w n p s ls = true)
    (h : ls.all (Fast.ok x y) = true) (hh : ls ≠ [])
    {r q t : ℝ} (hx : x.covers r) (hy : y.covers q) (ht : s.contains t) :
    0 < (Expr.residual p).value r q t := by
  have hr := assemble_pos hx hy ht h hh
  rw [← Fast.identity_sound hid] at hr
  exact pos_of_mul_pos_right hr (by positivity)

/-- Bounds for the non-anchor chords. -/
theorem covers_dist {x y : Point} {w : Window} {b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hw : 0 < w.den) (hl : (w.lo : ℝ)^2 ≤ (2-2*b)*(w.den:ℝ)^2)
    (hh : 2*(w.den:ℝ) < w.hi) (hb : inner ℝ x y ≤ b) : w.covers ‖x-y‖ := by
  refine ⟨hw,?_,?_⟩
  · have h : (w.lo:ℝ)^2 ≤ (‖x-y‖*(w.den:ℝ))^2 := by
      rw [mul_pow,chord_sq hx hy]
      exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact le_of_sq_le_sq h (by positivity)
  have he : ‖x-y‖ ≤ 2 := by simpa [hx,hy,one_add_one_eq_two] using norm_sub_le x y
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity)) hh

end N16.Separation
