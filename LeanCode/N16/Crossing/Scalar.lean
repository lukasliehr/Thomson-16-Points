module
public import N16.Crossing.Partition

/-! # Scalar estimates for a crossing quadrilateral

The stronger stationary cap simplifies the estimate. The two projections
of the weighted midpoints already force the sum of the two absolute
imbalances below 41/100.
-/
@[expose] public section
namespace N16.Crossing
set_option maxHeartbeats 1500000

/-- The imbalance of two weighted pairs of anchors. -/
theorem mass {A B t : ℝ} (ht : 0 < t)
    (h₁ : 13/20 + 7/20 * |A| ≤ 717/1000*t)
    (h₂ : 13/20 + 7/20 * |B| ≤ 717/1000*t⁻¹) :
    A^2+B^2 ≤ 17/100 := by
  have eq := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have e : 717/1000*t * (717/1000*t⁻¹) = (717/1000:ℝ)^2 := by field_simp
  rw [e] at eq
  have le : |A| + |B| ≤ 41/100 := by linarith [mul_nonneg (abs_nonneg A) (abs_nonneg B)]
  have l := pow_le_pow_left₀ (by positivity) le 2
  nlinarith [sq_abs A,sq_abs B,mul_nonneg (abs_nonneg A) (abs_nonneg B)]

noncomputable def lengthSq (A u : ℝ) : ℝ := (1+u)/2 + (1-u)/2*A^2

private theorem length_bound {A u : ℝ} (ha : A^2 ≤ 17/100) (hu : 3/10 ≤ u) :
    13/20 + 7/20*A^2 + 83/200*(u-3/10) ≤ lengthSq A u := by
  unfold lengthSq
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]

private theorem scalar_square {V D : ℝ} (hv : 0 ≤ V) (hv' : V ≤ 17/100)
    (hd : 0 ≤ D) (hd' : D ≤ 84/100) :
    (13/20 + 21/125*V + 13/80*D)^2 ≤
      (13/20)^2 + (13/20)*(7/20*V + 83/200*D) := by
  linarith [mul_le_mul_of_nonneg_right hv' hv, mul_le_mul_of_nonneg_right hv' hd,
    mul_le_mul_of_nonneg_right hd' hd]

theorem lower_projection {A B u v r : ℝ} (h : A^2+B^2 ≤ 17/100)
    (hu : 3/10 ≤ u) (hu' : u ≤ 717/1000) (hv : 3/10 ≤ v) (hv' : v ≤ 717/1000)
    (hr : 0 ≤ r) (he : r^2 = lengthSq A u * lengthSq B v) :
    4*(13/20) + 4*(4/25)*(A^2+B^2+A^2*B^2) + 13/20*(u+v-3/5) ≤ 4*r := by
  have h₁ := length_bound (A := A) (by linarith [sq_nonneg B]) hu
  have h₂ := length_bound (A := B) (by linarith [sq_nonneg A]) hv
  have h₃ : (13/20:ℝ) ≤ lengthSq A u := by linarith [sq_nonneg A]
  have h₄ : (13/20:ℝ) ≤ lengthSq B v := by linarith [sq_nonneg B]
  have hs := scalar_square (V := A^2+B^2) (D := u+v-3/5)
    (by positivity) h (by linarith) (by linarith)
  have hl : 13/20 + 21/125*(A^2+B^2) + 13/80*(u+v-3/5) ≤ r := by
    refine le_of_sq_le_sq ?_ hr
    rw [he]
    linarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
  have m : A^2*B^2 ≤ 1/20*(A^2+B^2) := by
    linarith [sq_nonneg (A^2-B^2),mul_le_mul_of_nonneg_right h
      (show 0 ≤ A^2+B^2 by positivity),sq_nonneg A,sq_nonneg B]
  linarith

noncomputable def side (s : ℝ) := s - 13/20 + 25/16*(s-13/20)^2

private theorem side_bound (w s : ℝ) :
    w*s ≤ side s + (13/20)*w + 4/25*(w-1)^2 := by
  unfold side
  linarith [sq_nonneg (5/4*(s-13/20) - 2/5*(w-1))]

theorem upper_projection (A B s t u v : ℝ) :
    (1+A)*(1+B)*s + (1+A)*(1-B)*t + (1-A)*(1+B)*u + (1-A)*(1-B)*v ≤
      side s + side t + side u + side v + 4*(13/20) + 4*(4/25)*(A^2+B^2+A^2*B^2) := by
  linarith [side_bound ((1+A)*(1+B)) s,side_bound ((1+A)*(1-B)) t,
    side_bound ((1-A)*(1+B)) u,side_bound ((1-A)*(1-B)) v]

end N16.Crossing
