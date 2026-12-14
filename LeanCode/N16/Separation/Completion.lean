module

public import N16.Separation.ModalBound

/-!
# Summing the shifted squares
-/

@[expose] public section

namespace N16.Separation

open Finset N11.Circ

noncomputable def PairData.H (d : PairData) (t : ℝ) : ℝ := univariate t d.h / (d.D : ℝ)

noncomputable def benefit (X Y z : Point) (gs : List Mode) : ℝ :=
  (Expr.sumForms Expr.linear gs).value ‖X-z‖ ‖Y-z‖ (inner ℝ X Y)

noncomputable def penalty (X Y : Point) (gs : List Mode) : ℝ :=
  (Expr.sumForms Expr.cost gs).value 0 0 (inner ℝ X Y)

private theorem side_lengths {X Y z : Point}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hz : ‖z‖ = 1) :
    Expr.first.value ‖X-z‖ ‖Y-z‖ (inner ℝ X Y) = 2 * (inner ℝ X z + inner ℝ Y z) ∧
    Expr.second.value ‖X-z‖ ‖Y-z‖ (inner ℝ X Y) = 2 * (inner ℝ X z - inner ℝ Y z) := by
  simp only [Expr.first,Expr.second,Expr.value,Nat.cast_ofNat]
  constructor
  · linear_combination -chord_sq hX hz - chord_sq hY hz
  · linear_combination -chord_sq hX hz + chord_sq hY hz

private theorem shifted_one {X Y a b : Point} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (x : Family) (hx : ∀ i, ‖x i‖ = 1) (Z : Finset (Fin 16))
    {R S : ℝ} (hp : R^2 = 8*(1+inner ℝ X Y)) (hq : S^2 = 8*(1-inner ℝ X Y))
    (hproj : ∀ z : Point, R * inner ℝ a z = 2*(inner ℝ X z + inner ℝ Y z) ∧
      S * inner ℝ b z = 2*(inner ℝ X z - inner ℝ Y z))
    (g : Mode) (D : ℕ) (hD : 0 < D) :
    2 * (∑ i ∈ Z, (Expr.linear g).value ‖X-x i‖ ‖Y-x i‖ (inner ℝ X Y) / ((D:ℝ)*K)) -
        (Expr.cost g).value 0 0 (inner ℝ X Y) / ((D:ℝ)*K^2) ≤
      ∑ i ∈ Z, ∑ j ∈ Z, (g.feat.term D).val (inner ℝ a (x i)) (inner ℝ a (x j))
        (inner ℝ (x i) (x j)) := by
  have hp' : ∀ r s, Expr.leftSq.value r s (inner ℝ X Y) = R^2 := by
    intro r s
    simp [Expr.leftSq, Expr.value, hp]
  have hq' : ∀ r s, Expr.rightSq.value r s (inner ℝ X Y) = S^2 := by
    intro r s
    simp [Expr.rightSq, Expr.value, hq]
  let α (i : Fin 16) := univariate (inner ℝ a (x i)) g.feat.radial
  have ev : ∀ i, (Expr.linear g).value ‖X-x i‖ ‖Y-x i‖ (inner ℝ X Y) =
      (g.weight : ℝ) * (g.offset R S * α i * axisKernel a g.freq b (x i)) := by
    intro i
    obtain ⟨hl,hr⟩ := side_lengths hX hY (hx i)
    exact linear_value hab g _ _ _ R S _ (hl.trans (hproj _).1.symm)
      (hr.trans (hproj _).2.symm) (hp' _ _) (hq' _ _)
  have he : ∀ i j, (g.feat.term D).val (inner ℝ a (x i)) (inner ℝ a (x j)) (inner ℝ (x i) (x j))
      = (g.weight : ℝ) / D * (α i * α j * axisKernel a g.freq (x i) (x j)) := by
    intro i j
    change (g.weight : ℝ) / D * α i * α j * axisKernel a g.freq (x i) (x j) = _
    ring
  have h := mul_le_mul_of_nonneg_left (kernel_square ha hb hab hx Z g.freq α (g.offset R S / K))
    (by positivity : 0 ≤ (g.weight : ℝ) / D)
  refine le_trans ?_ (h.trans_eq ?_)
  · simp only [ev, cost_value g _ _ _ R S (hp' _ _) (hq' _ _), ← sum_div, ← mul_sum]
    simp only [mul_assoc, ← mul_sum]
    apply le_of_eq
    ring
  · simp only [he, ← mul_sum]

theorem completion {X Y : Point} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (htl : -1 < inner ℝ X Y) (hth : inner ℝ X Y < 1)
    {x : Family} (hx : ∀ i, ‖x i‖ = 1) (Z : Finset (Fin 16)) (d : PairData)
    (hD : 0 < d.D)
    (hid : (difference d.h d.h0 (d.modes.map Mode.feat)).check = true) :
    2 * (∑ i ∈ Z, benefit X Y (x i) d.modes / ((d.D:ℝ)*K)) -
      2 * (penalty X Y d.modes / (2*(d.D:ℝ)*K^2)) ≤
      ∑ i ∈ Z, ∑ j ∈ Z, (d.H (inner ℝ (x i) (x j)) - (d.h0 : ℝ) / d.D) := by
  obtain ⟨a,b,R,S,ha,hb,hab,hp,hq,hproj⟩ := axes hX hY rfl htl hth
  have aux : ∀ gs : List Mode,
      2 * (∑ i ∈ Z, benefit X Y (x i) gs / ((d.D:ℝ)*K)) -
      penalty X Y gs / ((d.D:ℝ)*K^2) ≤
      ∑ i ∈ Z, ∑ j ∈ Z,
        (expansion (gs.map Mode.feat)).value (inner ℝ a (x i)) (inner ℝ a (x j))
          (inner ℝ (x i) (x j)) / (d.D : ℝ) := by
    intro gs
    induction gs with
    | nil => simp [benefit,penalty,Expr.sumForms,expansion,Expr.value]
    | cons g gs ih =>
      have one := shifted_one hX hY ha hb hab x hx Z hp hq hproj g d.D hD
      simp only [benefit, penalty, List.map_cons, Expr.sumForms, expansion, Expr.value,
        add_div, sum_add_distrib, form_value]
      unfold benefit penalty at ih
      linarith
  have hs : ∀ i j, d.H (inner ℝ (x i) (x j)) - (d.h0 : ℝ) / d.D =
      (expansion (d.modes.map Mode.feat)).value (inner ℝ a (x i)) (inner ℝ a (x j))
        (inner ℝ (x i) (x j)) / (d.D : ℝ) := by
    intro i j
    have h := Expr.check_sound hid (inner ℝ a (x i)) (inner ℝ a (x j)) (inner ℝ (x i) (x j))
    rw [difference, Expr.value, Expr.value, horner_value, Expr.value, Expr.value] at h
    rw [PairData.H, ← sub_div, sub_eq_zero.mp h]
  simp only [hs]
  rw [show 2 * (penalty X Y d.modes / (2*(d.D:ℝ)*K^2)) =
    penalty X Y d.modes / ((d.D:ℝ)*K^2) by ring]
  exact aux d.modes

end N16.Separation
