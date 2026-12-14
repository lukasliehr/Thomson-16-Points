module

public import N16.Separation.Stationary

/-!
# Using an asymmetric chord box on a pair with no common contact

The two marked charges play symmetric roles in the scalar polynomial.
For each remaining charge either one of the two chords may be the long
one. The choice need not be the same for all fourteen charges.
-/

@[expose] public section

namespace N16.Separation

namespace Expr

theorem swap_hom (r s t : ℝ) (c : List Signed) :
    (hom first leftSq c).value r s t = (hom first leftSq c).value s r t := by
  have ha : first.value r s t = first.value s r t := by
    simp only [first,value]
    ring
  have hb : leftSq.value r s t = leftSq.value s r t := rfl
  induction c with
  | nil => rfl
  | cons a cs ih =>
    cases cs with
    | nil => rfl
    | cons b cs =>
      rw [hom,value,value,value,power_value]
      simp only [value,ha,ih,power_value,hb]
      rfl

theorem swap_angle (r s t : ℝ) (k : ℕ) :
    (azimuth k).value r s t = (azimuth k).value s r t := by
  have eq : ∀ a b : Expr, (rq a b k).1.value r s t = (N11.Circ.circ (a.value r s t) (b.value r s t) k).1 :=
    fun a b => congrArg Prod.fst (rq_value _ _ _ a b k)
  have eq' : ∀ a b : Expr, (rq a b k).1.value s r t = (N11.Circ.circ (a.value s r t) (b.value s r t) k).1 :=
    fun a b => congrArg Prod.fst (rq_value _ _ _ a b k)
  have he : first.value r s t = first.value s r t := by simp only [first,value]; ring
  have hs : second.value r s t = -second.value s r t := by simp only [second,value]; ring
  simp only [azimuth, eq, eq', value, he, hs, neg_mul_neg]
  rfl

theorem swap_linear (r s t : ℝ) (g : Mode) :
    (linear g).value r s t = (linear g).value s r t := by
  have h : first.value r s t = first.value s r t := by simp only [first,value]; ring
  cases h₁ : g.angleOdd <;> cases h₂ : g.radialOdd <;>
    simp only [linear, radial, h₁, h₂, if_true, if_false, Bool.false_eq_true, value, coeff,
      swap_angle r s t, swap_hom r s t,h]

theorem swap_residual (r s t : ℝ) (d : PairData) :
    (residual d).value r s t = (residual d).value s r t := by
  have h : (constant d).value r s t = (constant d).value s r t := by
    simp only [constant,support,value,coeff,cost_const _ r s t, cost_const _ s r t]
  have h' : (sumForms linear d.modes).value r s t = (sumForms linear d.modes).value s r t := by
    rw [sumForms_value,sumForms_value]
    congr 1
    exact List.map_congr_left fun g _ => swap_linear r s t g
  simp only [residual,value,power_value,h,h',third,coeff]
  ring

end Expr

def NoCommon (X : Family) (i j : Fin 16) : Prop :=
  ∀ k, k ≠ i → k ≠ j → inner ℝ (X i) (X k) ≤ 3/10 ∨ inner ℝ (X j) (X k) ≤ 3/10

def GapOn (L R : ℝ) : Prop :=
  ∀ {X : Family}, (∀ i, ‖X i‖ = 1) → Function.Injective X → Balanced X →
    N16.energy X ≤ 92911655303/10^9 → ∀ i j, i ≠ j → NoCommon X i j →
    L ≤ inner ℝ (X i) (X j) → inner ℝ (X i) (X j) < R → False

theorem gap_union {L M R : ℝ} (a : GapOn L M) (b : GapOn M R) : GapOn L R := by
  intro X hu hi hb he i j hij hn hl hr
  rcases lt_or_ge (inner ℝ (X i) (X j)) M with h | h
  · exact a hu hi hb he i j hij hn hl h
  · exact b hu hi hb he i j hij hn h hr

theorem Checked.gap {d : PairData} {X Y : Window} {s : Span} {ls : List Slice}
    {w : CAP.UniPos.Params} {hp : ℕ} {l : List ℕ} (h : Checked d X Y s ls w hp l)
    {L R : ℝ} (hl : -1 < L) (hs : ∀ t, L ≤ t → t < R → s.contains t)
    (hx : 0 < X.den) (hy : 0 < Y.den)
    (hxl : (X.lo : ℝ)^2 ≤ (2-2*(3/10))*(X.den:ℝ)^2)
    (hyl : (Y.lo : ℝ)^2 ≤ (2-2*(717/1000))*(Y.den:ℝ)^2)
    (hxh : 2*(X.den:ℝ)<X.hi) (hyh : 2*(Y.den:ℝ)<Y.hi) : GapOn L R := by
  intro A hu hi hb he i j hij hn l₁ h₁
  refine pair_impossible d h.den h.shift (poly_bound h.den h.connect h.lower) h.diagonal
    h.square hu hi hb hij he (hl.trans_le l₁) ?_
  intro k hk
  obtain ⟨hkj,hki⟩ := others_iff.mp hk
  have ht := hs _ l₁ h₁
  rcases hn k hki hkj with h₀ | h₀
  · exact h.positive (covers_dist (hu i) (hu k) hx hxl hxh h₀)
      (covers_dist (hu j) (hu k) hy hyl hyh (stationary hu hi hb he j k hkj.symm).le) ht
  · rw [Expr.swap_residual]
    exact h.positive (covers_dist (hu j) (hu k) hx hxl hxh h₀)
      (covers_dist (hu i) (hu k) hy hyl hyh (stationary hu hi hb he i k hki.symm).le) ht

end N16.Separation
