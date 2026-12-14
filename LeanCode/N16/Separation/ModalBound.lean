module

public import N16.Separation.Recurrence

/-!
# A marked-pair linear contribution from every circular feature

The angular factor for mode 2k is computed by the doubled-angle
recurrence. This keeps both the linear term and the squared penalty
polynomial in the two chord lengths and the anchor dot product.
-/

@[expose] public section

namespace N16.Separation

open Finset N11.Circ

noncomputable def signed (s : Signed) : ℝ := (s.1 : ℝ) - s.2

noncomputable def Mode.offset (m : Mode) (R S : ℝ) : ℝ :=
  signed m.amp * R^m.exp * S^(2*m.angle)

theorem radial_value (g : Mode) (r s t R u : ℝ)
    (hu : Expr.first.value r s t = R*u)
    (hp : Expr.leftSq.value r s t = R^2) :
    (Expr.radial g).value r s t =
      R^(2*g.rd+(if g.radialOdd then 1 else 0)) * univariate u g.feat.radial := by
  rw [Expr.radial, Expr.value, Expr.hom_value _ _ _ _ _ _ _ hu hp]
  cases h : g.radialOdd <;>
    simp [Mode.feat, Mode.rd, h, Expr.value, univariate, pow_succ]
  rw [hu]
  ring

theorem azimuth_value (k : ℕ) (r s t R S u v : ℝ)
    (hu : Expr.first.value r s t = R*u)
    (hv : Expr.second.value r s t = S*v)
    (hp : Expr.leftSq.value r s t = R^2) (hq : Expr.rightSq.value r s t = S^2) :
    (Expr.azimuth k).value r s t =
    (R*S)^(2*k) * Cq v (1-u^2) (2*k) := by
  unfold Expr.azimuth
  dsimp only
  rw [← Cq_scale, ← Cq_double]
  have hc := congrArg Prod.fst (Expr.rq_value r s t
    (.minus (.times (.times (.num 2) .leftSq) (.times .second .second))
      (.times .rightSq (.minus .leftSq (.times .first .first))))
    (.times (.times .rightSq (.minus .leftSq (.times .first .first)))
      (.times .rightSq (.minus .leftSq (.times .first .first)))) k)
  simp only [Expr.value, hp, hq, hu, hv, Nat.cast_ofNat] at hc
  rw [hc]
  unfold Cq
  congr 2 <;> ring

theorem linear_value {a b : Point} (hab : inner ℝ a b = 0)
    (g : Mode) (r s t R S : ℝ) (z : Point)
    (hu : Expr.first.value r s t = R * inner ℝ a z)
    (hv : Expr.second.value r s t = S * inner ℝ b z)
    (hp : Expr.leftSq.value r s t = R^2) (hq : Expr.rightSq.value r s t = S^2) :
    (Expr.linear g).value r s t = (g.weight : ℝ) * (g.offset R S *
      univariate (inner ℝ a z) g.feat.radial * axisKernel a g.freq b z) := by
  cases h : g.angleOdd
  · simp only [Expr.linear, h, Bool.false_eq_true, if_false]
    rw [Expr.value, Expr.value, Expr.value, radial_value _ _ _ _ _ _ hu hp,
      azimuth_value _ _ _ _ _ _ _ _ hu hv hp hq]
    simp only [Expr.coeff, Expr.value, Mode.offset, Mode.exp, Mode.freq, signed, h,
      Bool.false_eq_true, if_false, Nat.add_zero, pow_add, mul_pow, axisKernel, hab,
      zero_mul, sub_zero, Cq]
    ring
  · simp [Expr.linear, h, Mode.offset, Mode.amp, signed, Expr.value]

theorem cost_value (g : Mode) (r s t R S : ℝ)
    (hp : Expr.leftSq.value r s t = R^2) (hq : Expr.rightSq.value r s t = S^2) :
    (Expr.cost g).value r s t = (g.weight : ℝ) * (g.offset R S)^2 := by
  cases h : g.angleOdd
  · simp only [Expr.cost, h, Bool.false_eq_true, if_false]
    rw [Expr.value, Expr.value, Expr.value, Expr.power_value, Expr.power_value, Expr.power_value,
      hp,hq]
    simp only [Mode.offset, Expr.coeff, Expr.value, signed, mul_pow, ← pow_mul]
    ring
  · simp [Expr.cost, h, Mode.offset, Mode.amp, signed, Expr.value]

theorem sumForms_value (f : Mode → Expr) (gs : List Mode) (r s t : ℝ) :
    (Expr.sumForms f gs).value r s t = (gs.map fun g => (f g).value r s t).sum := by
  induction gs with
  | nil => simp [Expr.sumForms, Expr.value]
  | cons g gs ih => simp only [Expr.sumForms, Expr.value, ih, List.map_cons, List.sum_cons]

end N16.Separation
