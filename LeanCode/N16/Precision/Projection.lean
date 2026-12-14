module
public import N16.Precision.Force
public import N16.Precision.Taylor
/-! # Orthogonal projection onto each tangent plane -/
@[expose] public section
noncomputable section
namespace N16.Precision
open Finset Analytic Local
set_option maxHeartbeats 1500000

def vector (u : ℕ → ℝ) : Point := WithLp.toLp 2 (fun k : Fin 3 => u k)

theorem norm_vector (u : ℕ → ℝ) : ‖vector u‖ = Real.sqrt (dot u u) := by
  rw [←Real.sqrt_sq (norm_nonneg (vector u)),EuclideanSpace.real_norm_sq_eq]
  unfold dot
  rw [←sum_fin3]
  simp only [pow_two]
  rfl

theorem inner_vector (Z : Fin 16 → Fin 3 → ℝ) (i : I) (u : ℕ → ℝ) :
    inner ℝ (toE Z i) (vector u) = dot (toN Z i) u := by
  unfold dot
  rw [←sum_fin3]
  simp [toE,vector,PiLp.inner_apply,toN_apply,mul_comm]

theorem project_le {x : Point} (hx : ‖x‖ = 1) (v : Point) :
    inner ℝ x (v - inner ℝ x v • x) = 0 ∧ ‖v - inner ℝ x v • x‖ ≤ ‖v‖ := by
  constructor
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
    ring
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v x,norm_smul,
      Real.norm_eq_abs,hx,mul_one,sq_abs]
    nlinarith [sq_nonneg (inner ℝ x v)]

theorem residual_of_tangent {Z : Fin 16 → Fin 3 → ℝ}
    (hu : ∀ i, ‖toE Z i‖ = 1) (ht : Tangential (toE Z) δ) :
    ResidualBound (toN Z) δ := by
  intro n hn u
  let i : I := ⟨n,hn⟩
  let v := vector u
  let x := toE Z
  let w := v - inner ℝ (x i) v • x i
  obtain ⟨hw,hl⟩ := project_le (hu i) v
  have b := ht i w hw
  change ‖w‖ ≤ ‖vector u‖ at hl
  rw [norm_vector] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ δ by unfold δ; positivity))
  refine le_trans (le_of_eq ?_) b
  congr 1
  change dot (frc (toN Z) (alpha (toN Z)) i) u -
    dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * dot (toN Z i) u = _
  rw [dot_frc,dot_frc,←sum_fin16,←sum_fin16,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j.val = i.val
  · rw [if_pos e,if_pos e,Fin.ext e]
    simp
  rw [if_neg e,if_neg e,alpha,fpot,dot_toN,←inner_toE,
    N11.Circ.one_div_dist (hu i) (hu j),div_pow,one_pow,dot_toN,←inner_toE,
    ←inner_vector,←inner_vector]
  unfold w v x
  rw [inner_sub_right,real_inner_smul_right]
  ring

end N16.Precision
