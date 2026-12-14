module

public import N16.Separation.Pair

/-!
# Completing the square against a marked direction

The projected reference vector has unit length and angle zero. Its
kernel pairing with each of the other points gives the linear term in
the completed square. No choice of an oriented orthonormal frame enters
the statement.
-/

@[expose] public section

namespace N16.Separation

open Finset N11.Circ

noncomputable def axisKernel (a : Point) (k : ℕ) (y z : Point) : ℝ :=
  (circ (inner ℝ y z - inner ℝ a y * inner ℝ a z)
    ((1 - inner ℝ a y ^ 2) * (1 - inner ℝ a z ^ 2)) k).1

private theorem realize {a : Point} (ha : ‖a‖ = 1) (k : ℕ) :
    ∃ c s : Point → ℝ, ∀ y z : Point, ‖y‖ = 1 → ‖z‖ = 1 →
      axisKernel a k y z = c y * c z + s y * s z := by
  obtain ⟨p,q,h⟩ := CAP.ThreePoint.frame_coords a ha
  have sq : ∀ y : Point, ‖y‖ = 1 → 1 - inner ℝ a y ^ 2 = p y ^ 2 + q y ^ 2 := by
    intro y hy
    have e := h y y
    rw [real_inner_self_eq_norm_sq, hy] at e
    linarith
  refine ⟨fun y => (cpow (p y) (q y) k).1, fun y => (cpow (p y) (q y) k).2, ?_⟩
  intro y z hy hz
  have e : inner ℝ y z - inner ℝ a y * inner ℝ a z = p y * p z + q y * q z := by
    rw [h y z]
    ring
  rw [axisKernel, e, sq y hy, sq z hz, circ_eq]
  exact qV2_circle _ _ _ _ _

/-- Scalar shift of one angular projection of the sum. -/
theorem kernel_square {a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    {x : Family} (hx : ∀ i, ‖x i‖ = 1) (Z : Finset (Fin 16)) (k : ℕ)
    (α : Fin 16 → ℝ) (r : ℝ) :
    2 * (∑ i ∈ Z, r * α i * axisKernel a k b (x i)) - r^2 ≤
      ∑ i ∈ Z, ∑ j ∈ Z, α i * α j * axisKernel a k (x i) (x j) := by
  obtain ⟨c,s,eq⟩ := realize ha k
  have unit : c b * c b + s b * s b = 1 := by
    rw [← eq b b hb hb, axisKernel, hab, real_inner_self_eq_norm_sq, hb, circ_eq]
    change qV2 _ _ k = 1
    rw [show (1:ℝ)^2 - 0 * 0 = 1 by norm_num,
      show (1 - (0:ℝ)^2) * (1 - 0^2) = 1^2 by norm_num, qV2_sq, one_pow]
  let C := ∑ i ∈ Z, α i * c (x i)
  let S := ∑ i ∈ Z, α i * s (x i)
  have lin : ∑ i ∈ Z, r * α i * axisKernel a k b (x i) =
      r * c b * C + r * s b * S := by
    unfold C S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [eq b (x i) hb (hx i)]
    ring
  have quad : ∑ i ∈ Z, ∑ j ∈ Z, α i * α j * axisKernel a k (x i) (x j) =
      C^2 + S^2 := by
    unfold C S
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [eq _ _ (hx i) (hx j)]
    ring
  rw [lin,quad]
  have e : C^2 + S^2 - (2 * (r * c b * C + r * s b * S) - r^2) =
      (C-r*c b)^2 + (S-r*s b)^2 := by
    linear_combination -r^2 * unit
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The projections used in the square bound. -/
theorem axes {X Y : Point} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    {t : ℝ} (ht : t = inner ℝ X Y) (htl : -1 < t) (hth : t < 1) :
    ∃ (a b : Point) (u v : ℝ), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      u^2 = 8*(1+t) ∧ v^2 = 8*(1-t) ∧ ∀ z : Point,
        u * inner ℝ a z = 2*(inner ℝ X z + inner ℝ Y z) ∧
        v * inner ℝ b z = 2*(inner ℝ X z - inner ℝ Y z) := by
  have h₁ : ‖X+Y‖^2 = 2 + 2*t := by rw [norm_add_sq_real, hX, hY, ht]; ring
  have h₂ : ‖X-Y‖^2 = 2 - 2*t := by rw [chord_sq hX hY, ht]
  have h₃ : inner ℝ (X+Y) (X-Y) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX, hY, real_inner_comm X Y]
    ring
  have d₁ : 0 < ‖X+Y‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e
    rw [← e] at h₁
    linarith)
  have d₂ : 0 < ‖X-Y‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e
    rw [← e] at h₂
    linarith)
  refine ⟨‖X+Y‖⁻¹ • (X+Y), ‖X-Y‖⁻¹ • (X-Y), 2*‖X+Y‖, 2*‖X-Y‖,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ d₁.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ d₂.ne']
  · rw [real_inner_smul_left, real_inner_smul_right, h₃, mul_zero, mul_zero]
  · rw [mul_pow, h₁]
    ring
  · rw [mul_pow, h₂]
    ring
  intro z
  rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_sub_left]
  constructor <;> field_simp

end N16.Separation
