module
public import N16.Crossing.Scalar

/-! # The polynomial inequality at a four-clique -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Crossing
open scoped RealInnerProductSpace

noncomputable def bary (x y : Point) (A : ℝ) : Point :=
  ((1+A)/2) • x + ((1-A)/2) • y

theorem bary_norm {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (A : ℝ) :
    ⟪bary x y A,bary x y A⟫ = lengthSq A ⟪x,y⟫ := by
  simp only [bary,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm x y,hx,hy]
  unfold lengthSq
  ring

theorem bary_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Point) :
    (a+b) • bary x y ((a-b)/(a+b)) = a • x + b • y := by
  unfold bary
  rw [smul_add,smul_smul,smul_smul]
  have h : 0 < a+b := by positivity
  rw [show (a+b)*((1+(a-b)/(a+b))/2) = a by field_simp; ring,
    show (a+b)*((1-(a-b)/(a+b))/2) = b by field_simp; ring]

theorem bary_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(a-b)/(a+b)| ≤ 1 := by
  rw [abs_div,abs_of_pos (show 0 < a+b by positivity),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

private theorem max_proj {x y z : Point} {B : ℝ} (hB : |B| ≤ 1)
    (hy : Related x y) (hz : Related x z) : ⟪x,bary y z B⟫ ≤ 717/1000 := by
  rw [bary,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [abs_le] at hB
  linarith [mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1+B by linarith),
    mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 1-B by linarith)]

theorem projection {x y z w : Point} {A B t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : Related x y) (hxz : Related x z) (hxw : Related x w)
    (hyz : Related y z) (hyw : Related y w)
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (ht : 0 < t)
    (e : bary x y A = t • bary z w B) :
    13/20 + 7/20 * |A| ≤ 717/1000*t := by
  rw [abs_le] at hA
  rcases le_total 0 A with ha|ha
  · have h : ⟪x,bary x y A⟫ ≤ t * (717/1000) := by
      rw [e,real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (max_proj hB hxz hxw) ht.le
    rw [bary,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hx] at h
    rw [abs_of_nonneg ha]
    linarith [mul_le_mul_of_nonneg_left hxy.1 (show 0 ≤ 1-A by linarith)]
  · have h : ⟪y,bary x y A⟫ ≤ t * (717/1000) := by
      rw [e,real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (max_proj hB hyz hyw) ht.le
    rw [bary,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hy,real_inner_comm x y] at h
    rw [abs_of_nonpos ha]
    linarith [mul_le_mul_of_nonneg_left hxy.1 (show 0 ≤ 1+A by linarith)]

def Condition (x y z w : Point) : Prop :=
  13/20 * (⟪x,y⟫ + ⟪z,w⟫ - 3/5) ≤
    side ⟪x,z⟫ + side ⟪x,w⟫ + side ⟪y,z⟫ + side ⟪y,w⟫

theorem crossing {x y z w : Point} {A B t : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hxy : Related x y) (hxz : Related x z) (hxw : Related x w)
    (hyz : Related y z) (hyw : Related y w) (hzw : Related z w)
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (ht : 0 < t)
    (e : bary x y A = t • bary z w B) :
    Condition x y z w := by
  have e' : bary z w B = t⁻¹ • bary x y A := by rw [e,inv_smul_smul₀ ht.ne']
  have m := mass ht (projection hx hy hxy hxz hxw hyz hyw hA hB ht e)
    (projection hz hw hzw hxz.symm hyz.symm hxw.symm hyw.symm hB hA (inv_pos.mpr ht) e')
  have r : 0 ≤ ⟪bary x y A,bary z w B⟫ := by
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  have er : ⟪bary x y A,bary z w B⟫^2 = lengthSq A ⟪x,y⟫ * lengthSq B ⟪z,w⟫ := by
    rw [←bary_norm hx hy, ←bary_norm hz hw, e, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have low := lower_projection m hxy.1 hxy.2 hzw.1 hzw.2 r er
  simp only [bary,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at low
  unfold Condition
  linarith only [low,upper_projection A B ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫]

/-- Every four-clique admits a pairing with the side inequality. The
first two and last two points are the two diagonal pairs. -/
theorem four (v : Fin 4 → Point) (hu : ∀ i, ‖v i‖ = 1)
    (hr : ∀ i j, i ≠ j → Related (v i) (v j)) :
    ∃ σ : Equiv.Perm (Fin 4), Condition (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) := by
  obtain ⟨σ,a,b,c,d,ha,hb,hc,hd,he⟩ := partition v hu hr
  have h (i j : Fin 4) (ne : i ≠ j) := hr (σ i) (σ j) (σ.injective.ne ne)
  refine ⟨σ,crossing (hu _) (hu _) (hu _) (hu _)
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
    (bary_limit ha hb) (bary_limit hc hd)
    (show 0 < (c+d)/(a+b) by positivity) ?_⟩
  rw [←bary_weight ha hb, ←bary_weight hc hd] at he
  rw [show (c+d)/(a+b) = (a+b)⁻¹*(c+d) by rw [div_eq_inv_mul], mul_smul, ←he,inv_smul_smul₀ (by positivity)]

#print axioms four
end N16.Crossing
