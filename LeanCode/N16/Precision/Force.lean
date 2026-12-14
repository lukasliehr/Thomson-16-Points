module
public import N16.Precision.Residual
/-!
# An intrinsic bound for the tangential force

Take the scalar product with an arbitrary tangent vector. The certified
radial term vanishes. Rounding the inverse cubes and rounding the three
force coordinates each cost at most 16 units at scale 2^200.
-/
@[expose] public section
noncomputable section
namespace N16.Precision
open Finset
set_option maxHeartbeats 1500000

def Tangential (x : Family) (δ : ℝ) : Prop :=
  ∀ (i : I) (v : Point), inner ℝ (x i) v = 0 →
    |∑ j : I, 1 / ‖x i - x j‖^3 * inner ℝ (x j) v| ≤ δ * ‖v‖

theorem Data.tangential {D : Data} (h : D.check = true)
    (hu : ∀ i, ‖D.tuple i‖ = 1) : Tangential D.tuple (32 / forceScale) := by
  intro i v hv
  let B : ℝ := forceScale
  have hp : 0 < B := by unfold B; exact_mod_cast (show 0 < forceScale by decide)
  let x := D.tuple
  let F (j : I) := 1 / ‖x i-x j‖^3 * inner ℝ (x j) v
  let G (j : I) := (D.w i j:ℝ) * inner ℝ (x j) v
  have eg : ∑ j : I, G j = inner ℝ (D.residual i) v := by
    simp only [Data.residual,inner_sub_left,sum_inner,real_inner_smul_left,hv,
      mul_zero,sub_zero,G,x]
  have hg : |∑ j : I, G j| ≤ 16 * ‖v‖ := by
    rw [eg]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (D.norm_residual h i) (norm_nonneg _))
  have he (j : I) : |B*F j - G j| ≤ ‖v‖ := by
    by_cases ne : i = j
    · subst j
      simp [F,G,x,hv]
    have h1 := D.weight_error h i j ne
    have h2 := abs_real_inner_le_norm (D.tuple j) v
    rw [hu,one_mul] at h2
    have eq : B*F j - G j =
        (B / ‖x i-x j‖^3 - D.w i j) * inner ℝ (x j) v := by
      unfold F G
      ring
    rw [eq,abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have es : |B * ∑ j : I, F j - ∑ j : I, G j| ≤ 16 * ‖v‖ := by
    rw [mul_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have a := sum_le_sum (s := (univ : Finset I)) (fun j _ => he j)
    simpa [I] using a
  change |∑ j : I, F j| ≤ 32 / B * ‖v‖
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,←abs_of_pos hp,←abs_mul]
  have hs := abs_add_le (B * ∑ j : I, F j - ∑ j : I, G j) (∑ j : I, G j)
  rw [sub_add_cancel] at hs
  linarith

theorem Tangential.image {x y : Family} {δ : ℝ} (h : Tangential x δ)
    (U : Point ≃ₗᵢ[ℝ] Point) (e : ∀ i, y i = U (x i)) : Tangential y δ := by
  intro i v hv
  obtain ⟨w,rfl⟩ := U.surjective v
  rw [e,U.inner_map_map] at hv
  simp only [e,←map_sub,U.norm_map,U.inner_map_map]
  exact h i w hv

def δ : ℝ := 32 / forceScale

theorem tangent : Tangential Upper.competitor δ :=
  Data.tangential (D := data) checked Upper.separation.unit

end N16.Precision
