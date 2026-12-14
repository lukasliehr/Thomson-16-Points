module
public import N16.Zonal.Geometry
public import N16.Graph.Star
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Four contacts in dimension three

A linear dependence of four unit vectors whose pair products are in
[3/10,717/1000] must have two positive and two negative coefficients.
This proves the crossing property without a topological drawing argument.
-/
@[expose] public section
namespace N16.Crossing
open Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

def Related (x y : Point) : Prop := 3/10 ≤ ⟪x,y⟫ ∧ ⟪x,y⟫ ≤ 717/1000

theorem Related.symm {x y : Point} (h : Related x y) : Related y x := by
  unfold Related
  rw [real_inner_comm]
  exact h

private theorem one_sided {x y z w : Point} {a b c d : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hxy : Related x y) (hxz : Related x z) (hxw : Related x w)
    (hyz : Related y z) (hyw : Related y w) (hzw : Related z w)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (e : a • x = b • y + c • z + d • w) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have t := congrArg (fun v => ⟪x,v⟫) e
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at t
  have low : 3/10*(b+c+d) ≤ a := by
    linarith [mul_le_mul_of_nonneg_left hxy.1 hb,mul_le_mul_of_nonneg_left hxz.1 hc,
      mul_le_mul_of_nonneg_left hxw.1 hd]
  have high : a ≤ 717/1000*(b+c+d) := by
    linarith [mul_le_mul_of_nonneg_left hxy.2 hb,mul_le_mul_of_nonneg_left hxz.2 hc,
      mul_le_mul_of_nonneg_left hxw.2 hd]
  have s := congrArg (fun v => ⟪v,v⟫) e
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at s
  simp only [
    real_inner_self_eq_norm_sq,hx,hy,hz,hw,one_pow,mul_one] at s
  rw [real_inner_comm y z,real_inner_comm y w,real_inner_comm z w] at s
  have m : (8:ℝ)/15*(b+c+d)^2 ≤ a^2 := by
    linarith [mul_le_mul_of_nonneg_left hyz.1 (mul_nonneg hb hc),
      mul_le_mul_of_nonneg_left hyw.1 (mul_nonneg hb hd),
      mul_le_mul_of_nonneg_left hzw.1 (mul_nonneg hc hd),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have upper := pow_le_pow_left₀ (by linarith : 0 ≤ a) high 2
  have tot : b+c+d = 0 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem partition (v : Fin 4 → Point) (hu : ∀ i, ‖v i‖ = 1)
    (hr : ∀ i j, i ≠ j → Related (v i) (v j)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b c d : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a • v (σ 0) + b • v (σ 1) = c • v (σ 2) + d • v (σ 3) := by
  have lin : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp [Point,finrank_euclideanSpace] at this
  obtain ⟨g,eq,k,hk⟩ := Fintype.not_linearIndependent_iff.mp lin
  let σ := Tuple.sort g
  let f := g ∘ σ
  let w := v ∘ σ
  have mon : Monotone f := Tuple.monotone_sort g
  have e : ∑ i, f i • w i = 0 := (Equiv.sum_comp σ (fun i => g i • v i)).trans eq
  rw [Fin.sum_univ_four] at e
  have absurd0 (a : f 0 = 0) (b : f 1 = 0) (c : f 2 = 0) (d : f 3 = 0) : False := by
    have z : ∀ j, f j = 0 := by intro j; fin_cases j <;> assumption
    apply hk
    simpa [f] using z (σ.symm k)
  have hw (i) : ‖w i‖ = 1 := hu _
  have wr (i j : Fin 4) (h : i ≠ j) : Related (w i) (w j) := hr _ _ (σ.injective.ne h)
  have le1 : f 0 ≤ f 1 := mon (by decide)
  have le2 : f 1 ≤ f 2 := mon (by decide)
  have le3 : f 2 ≤ f 3 := mon (by decide)
  have neg : f 1 < 0 := by
    by_contra! h
    have ee : (-f 0) • w 0 = f 1 • w 1 + f 2 • w 2 + f 3 • w 3 := by
      rw [neg_smul]
      exact neg_eq_of_add_eq_zero_right (by rw [←add_assoc, ←add_assoc]; exact e)
    obtain ⟨a,b,c,d⟩ := one_sided (hw 0) (hw 1) (hw 2) (hw 3)
      (wr _ _ (by decide)) (wr _ _ (by decide)) (wr _ _ (by decide))
      (wr _ _ (by decide)) (wr _ _ (by decide)) (wr _ _ (by decide))
      h (h.trans le2) ((h.trans le2).trans le3) ee
    exact absurd0 (neg_eq_zero.mp a) b c d
  have pos : 0 < f 2 := by
    by_contra! h
    have ee : f 3 • w 3 = (-f 0) • w 0 + (-f 1) • w 1 + (-f 2) • w 2 := by
      simp only [neg_smul]
      rw [← neg_add, ← neg_add]
      exact eq_neg_of_add_eq_zero_right e
    obtain ⟨a,b,c,d⟩ := one_sided (hw 3) (hw 0) (hw 1) (hw 2)
      (wr _ _ (by decide)) (wr _ _ (by decide)) (wr _ _ (by decide))
      (wr _ _ (by decide)) (wr _ _ (by decide)) (wr _ _ (by decide))
      (by linarith) (by linarith) (by linarith) ee
    exact absurd0 (neg_eq_zero.mp b) (neg_eq_zero.mp c) (neg_eq_zero.mp d) a
  refine ⟨σ,-f 0,-f 1,f 2,f 3,by linarith,by linarith,pos,pos.trans_le le3,?_⟩
  change (-f 0) • w 0 + (-f 1) • w 1 = f 2 • w 2 + f 3 • w 3
  rw [neg_smul,neg_smul,←neg_add]
  exact neg_eq_of_add_eq_zero_right (by rw [←add_assoc]; exact e)

end N16.Crossing
