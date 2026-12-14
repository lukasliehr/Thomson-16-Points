module

public import N16.Separation.Completion

/-!
# Scalar polynomial positivity gives an exclusion of a stationary pair
-/

@[expose] public section

namespace N16.Separation

open Finset

theorem K_pos : (0 : ℝ) < K := by norm_num [K]

theorem support_le (a : ℕ) {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y)
    (r s : ℝ) :
    (Expr.support a).value r s (inner ℝ x y) / K ≤ 1 / ‖x-y‖ := by
  let w : ℝ := a / 2^24
  let v := ‖x-y‖
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : 0 < v := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : (Expr.support a).value r s (inner ℝ x y) / K = 3*w/2 - w^3*(1-inner ℝ x y) := by
    simp only [Expr.support, Expr.value, K, w]
    push_cast
    ring
  rw [he, le_div_iff₀ hv]
  have h : v^2 = 2 - 2*inner ℝ x y := chord_sq hx hy
  have h' : (3*w/2 - w^3*(1-inner ℝ x y))*v =
      1 - (w*v-1)^2*(w*v+2)/2 := by
    linear_combination w^3*v/2 * h
  rw [h']
  exact sub_le_self _ (by positivity)

theorem cost_const (gs : List Mode) (r s t : ℝ) :
    (Expr.sumForms Expr.cost gs).value r s t = (Expr.sumForms Expr.cost gs).value 0 0 t := by
  rw [sumForms_value, sumForms_value]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  cases h : g.angleOdd <;> simp only [Expr.cost, h, Bool.false_eq_true, if_false, if_true,
    Expr.value, Expr.power_value, Expr.coeff, Expr.leftSq, Expr.rightSq]

private theorem clear (D K q e f h g t L C r s : ℝ) (hd : 0 < D) (hk : 0 < K)
    (hr : 0 < r) (hs : 0 < s) :
    r ^ 3 * s ^ 3 * (2*D*((K+q*(1+t))*f) + 2*K^2*(98*h-7*g) - C - 2*D*K*e +
      28*K*L) + (28*D*K^2*(r^2*s^3+s^2*r^3) +
        14*D*K*q*((2-s^2-t*(2-r^2))*s^3+(2-r^2-t*(2-s^2))*r^3)) =
    2*D*K^2*r^3*s^3 * ((1+q/K*(1+t))*(f/K) + 91*(h/D) - 7*(g/D-h/D) -
      C/(2*D*K^2) + 14*(1/r+1/s+L/(D*K)+q/K*(((1-s^2/2)-t*(1-r^2/2))/r^3+
        ((1-r^2/2)-t*(1-s^2/2))/s^3)) - e/K) := by
  field_simp
  ring

theorem residual_value (d : PairData) (hD : 0 < d.D) {X Y z : Point}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hz : ‖z‖ = 1) (hXz : X ≠ z) (hYz : Y ≠ z) :
    (Expr.residual d).value ‖X-z‖ ‖Y-z‖ (inner ℝ X Y) =
      2*(d.D:ℝ)*(K:ℝ)^2*‖X-z‖^3*‖Y-z‖^3 *
      ((1+signed d.force / K*(1+inner ℝ X Y)) *
      ((Expr.support d.tangent).value ‖X-z‖ ‖Y-z‖ (inner ℝ X Y)/K) +
      91*((d.h0:ℝ)/d.D) - 7*((d.h1:ℝ)/d.D-(d.h0:ℝ)/d.D) -
      penalty X Y d.modes/(2*(d.D:ℝ)*(K:ℝ)^2) +
      14*(1/‖X-z‖+1/‖Y-z‖+benefit X Y z d.modes/((d.D:ℝ)*K) +
        signed d.force/K * forcePiece X Y z) - 92911655303/10^9) := by
  have hr : 0 < ‖X-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hXz)
  have hs : 0 < ‖Y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hYz)
  have h₁ : inner ℝ X z = 1 - ‖X-z‖^2/2 := by linarith [chord_sq hX hz]
  have h₂ : inner ℝ Y z = 1 - ‖Y-z‖^2/2 := by linarith [chord_sq hY hz]
  have ht : (92911655303:ℝ)/10^9 = ((92911655303*2^80:ℕ):ℝ)/K := by norm_num [K]
  simp only [Expr.residual, Expr.constant, Expr.third, Expr.value, Expr.coeff, Expr.power_value,
    benefit, penalty, signed]
  rw [cost_const,forcePiece,h₁,h₂,ht]
  push_cast
  exact clear _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) K_pos hr hs

theorem pair_impossible (d : PairData) (hD : 0 < d.D)
    (hforce : -1/2 ≤ signed d.force / K)
    (hminor : ∀ t, -1 ≤ t → t < 1 → d.H t ≤ 1 / Real.sqrt (2 - 2*t))
    (hdiag : d.H 1 = (d.h1 : ℝ)/d.D)
    (hid : (difference d.h d.h0 (d.modes.map Mode.feat)).check = true)
    {x : Family} (hu : ∀ k, ‖x k‖ = 1) (hi : Function.Injective x) (bal : Balanced x)
    {i j : Fin 16} (hne : i ≠ j) (hE : N16.energy x ≤ 92911655303 / 10^9)
    (htl : -1 < inner ℝ (x i) (x j))
    (hs : ∀ k ∈ others i j, 0 <
      (Expr.residual d).value ‖x i-x k‖ ‖x j-x k‖ (inner ℝ (x i) (x j))) : False := by
  have ht := (inner_lt_one_iff_real_of_norm_eq_one (hu i) (hu j)).mpr (hi.ne hne)
  refine pair_contra hu hi bal hne hE d.H
    (fun z => benefit (x i) (x j) z d.modes/((d.D:ℝ)*K))
    ((d.h0:ℝ)/d.D) (signed d.force / K)
    (penalty (x i) (x j) d.modes/(2*(d.D:ℝ)*(K:ℝ)^2)) hminor
    (completion (hu i) (hu j) htl ht hu (others i j) d hD hid) ?_
  intro k hk
  have hw : 0 ≤ 1 + signed d.force/K*(1+inner ℝ (x i) (x j)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hforce) (by linarith : 0 ≤ 1+inner ℝ (x i) (x j))]
  have hl := mul_le_mul_of_nonneg_left (support_le d.tangent (hu i) (hu j) (hi.ne hne)
    ‖x i-x k‖ ‖x j-x k‖) hw
  obtain ⟨hb,ha⟩ := others_iff.mp hk
  have hp := hs k hk
  rw [residual_value d hD (hu i) (hu j) (hu k) (hi.ne ha.symm) (hi.ne hb.symm)] at hp
  have pos := pos_of_mul_pos_right hp (by positivity)
  rw [hdiag, div_eq_mul_one_div (1+_)]
  linarith only [pos, hl]

end N16.Separation
