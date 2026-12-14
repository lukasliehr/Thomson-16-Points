module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Common neighbors of a contact edge

Let two unit vectors u,v have dot product between 3/10 and 717/1000.
Use their normalized sum and difference as the first two axes. Among
three common neighbors two have the same sign of the third coordinate.
Explicit coordinate bounds then make those two neighbors contacts.
No spherical embedding argument is needed.
-/

@[expose] public section

namespace N16.Graph
open scoped RealInnerProductSpace
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private def Band (A B a b c : ℝ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ 0 ≤ c ∧
  3/5 + B * |b| ≤ A * a ∧ A * a + B * |b| ≤ 717/500

private theorem low_band {A B a b c : ℝ}
    (hA : 161/100 ≤ A) (hA' : A ≤ 1762/1000) (hB : 948/1000 ≤ B)
    (h : Band A B a b c) :
    34/100 ≤ a ∧ a ≤ 891/1000 ∧ |b| ≤ 44/100 ∧ 45/100 ≤ c ∧ c ≤ 95/100 := by
  obtain ⟨eq,hc,h₁,h₂⟩ := h
  have hw := abs_nonneg b
  have hw' := mul_le_mul_of_nonneg_right hB hw
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith) (show 0 < A by linarith)
  have hlo : 34/100 ≤ a := by
    linarith [mul_le_mul_of_nonneg_right hA' ha]
  have hhi : a ≤ 891/1000 - 58/100 * |b| := by
    linarith [mul_le_mul_of_nonneg_right hA ha]
  have hb : |b| ≤ 44/100 := by linarith
  have hs : a ^ 2 + b ^ 2 ≤ (891/1000 : ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ ha hhi 2, sq_abs b,
      mul_nonneg hw (sub_nonneg.mpr hb), hw]
  refine ⟨hlo, by linarith, hb, ?_, ?_⟩
  · nlinarith only [eq,hc,hs]
  · nlinarith only [eq,hlo,sq_nonneg b]

private theorem high_band {A B a b c : ℝ}
    (hA : 176/100 ≤ A) (hA' : A ≤ 1854/1000) (hB : 752/1000 ≤ B)
    (h : Band A B a b c) :
    32/100 ≤ a ∧ a ≤ 815/1000 ∧ |b| ≤ 555/1000 ∧ 57/100 ≤ c ∧ c ≤ 95/100 ∧
    (44/100 ≤ |b| → 1/2 ≤ a ∧ a ≤ 631/1000 ∧ c ≤ 75/100) := by
  obtain ⟨eq,hc,h₁,h₂⟩ := h
  have hw := abs_nonneg b
  have hw' := mul_le_mul_of_nonneg_right hB hw
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith) (show 0 < A by linarith)
  have htop := mul_le_mul_of_nonneg_right hA' ha
  have hlo : 32/100 ≤ a := by linarith
  have hhi : a ≤ 815/1000 - 42/100 * |b| := by
    linarith [mul_le_mul_of_nonneg_right hA ha]
  have hb : |b| ≤ 555/1000 := by linarith
  have hs : a ^ 2 + b ^ 2 ≤ (815/1000 : ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ ha hhi 2, sq_abs b,
      mul_nonneg hw (sub_nonneg.mpr hb), hw]
  refine ⟨hlo, by linarith, hb, ?_, ?_, ?_⟩
  · nlinarith only [eq,hc,hs]
  · nlinarith only [eq,hlo,sq_nonneg b]
  · intro hb'
    have h : 1/2 ≤ a := by linarith
    refine ⟨h, by linarith, ?_⟩
    nlinarith only [eq,h,hb',sq_abs b]

private theorem gap_sq {x y l u : ℝ}
    (hx : l ≤ x) (hx' : x ≤ u) (hy : l ≤ y) (hy' : y ≤ u) :
    (x-y)^2 ≤ (u-l)^2 := by
  apply sq_le_sq' <;> linarith

private theorem band_distance {A B a b c d e f t : ℝ}
    (ht : 3/10 ≤ t) (ht' : t ≤ 717/1000)
    (hA : 0 ≤ A) (ha : A^2 = 2+2*t)
    (hB : 0 ≤ B) (hb : B^2 = 2-2*t)
    (hx : Band A B a b c) (hy : Band A B d e f) :
    (a-d)^2 + (b-e)^2 + (c-f)^2 < 7/5 := by
  rcases le_total t (11/20) with h | h
  · have l : 161/100 ≤ A := by nlinarith
    have u : A ≤ 1762/1000 := by nlinarith
    have v : 948/1000 ≤ B := by nlinarith
    obtain ⟨a₁,a₂,b₂,c₁,c₂⟩ := low_band l u v hx
    obtain ⟨d₁,d₂,e₂,f₁,f₂⟩ := low_band l u v hy
    obtain ⟨b₁,b₂⟩ := abs_le.mp b₂
    obtain ⟨e₁,e₂⟩ := abs_le.mp e₂
    linarith only [gap_sq a₁ a₂ d₁ d₂, gap_sq b₁ b₂ e₁ e₂, gap_sq c₁ c₂ f₁ f₂]
  · have l : 176/100 ≤ A := by nlinarith
    have u : A ≤ 1854/1000 := by nlinarith
    have v : 752/1000 ≤ B := by nlinarith
    obtain ⟨a₁,a₂,b₂,c₁,c₂,tight₁⟩ := high_band l u v hx
    obtain ⟨d₁,d₂,e₂,f₁,f₂,tight₂⟩ := high_band l u v hy
    by_cases large : 44/100 ≤ |b| ∧ 44/100 ≤ |e|
    · obtain ⟨a₃,a₄,c₃⟩ := tight₁ large.1
      obtain ⟨d₃,d₄,f₃⟩ := tight₂ large.2
      obtain ⟨b₁,b₂⟩ := abs_le.mp b₂
      obtain ⟨e₁,e₂⟩ := abs_le.mp e₂
      linarith only [gap_sq a₃ a₄ d₃ d₄, gap_sq b₁ b₂ e₁ e₂, gap_sq c₁ c₃ f₁ f₃]
    · have hbe : (b-e)^2 ≤ (995/1000 : ℝ)^2 := by
        have hsum : |b| + |e| ≤ 995/1000 := by
          rcases not_and_or.mp large with h | h <;> linarith
        apply sq_le_sq' <;> linarith [neg_le_abs b, le_abs_self b, neg_le_abs e, le_abs_self e]
      linarith only [gap_sq a₁ a₂ d₁ d₂, hbe, gap_sq c₁ c₂ f₁ f₂]

/-- A common neighbor under the sharper stationary separation bound. -/
def InLens (u v x : V₃) : Prop :=
  ‖x‖ = 1 ∧ 3/10 ≤ ⟪u,x⟫ ∧ ⟪u,x⟫ ≤ 717/1000 ∧
  3/10 ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ 717/1000

private noncomputable def height (e f x : V₃) : ℝ :=
  (e 1 * f 2 - e 2 * f 1) * x 0 + (e 2 * f 0 - e 0 * f 2) * x 1 +
  (e 0 * f 1 - e 1 * f 0) * x 2

set_option maxHeartbeats 1500000 in
private theorem frame {e f : V₃} (he : ⟪e,e⟫ = 1) (hf : ⟪f,f⟫ = 1)
    (hef : ⟪e,f⟫ = 0) (x y : V₃) :
    ⟪x,y⟫ = ⟪e,x⟫ * ⟪e,y⟫ + ⟪f,x⟫ * ⟪f,y⟫ + height e f x * height e f y := by
  have det : height e f x * height e f y =
      (⟪e,e⟫ * ⟪f,f⟫ - ⟪e,f⟫ ^ 2) * ⟪x,y⟫ -
      ⟪e,e⟫ * ⟪f,x⟫ * ⟪f,y⟫ - ⟪f,f⟫ * ⟪e,x⟫ * ⟪e,y⟫ +
      ⟪e,f⟫ * (⟪e,x⟫ * ⟪f,y⟫ + ⟪f,x⟫ * ⟪e,y⟫) := by
    have coord (a b : V₃) : ⟪a,b⟫ = a 0*b 0 + a 1*b 1 + a 2*b 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    simp only [height, coord]
    ring
  rw [det, he, hf, hef]
  ring

private theorem toBand {u v e f x : V₃} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (es : e = A⁻¹ • (u + v)) (fs : f = B⁻¹ • (u - v))
    (he : ⟪e,e⟫ = 1) (hf : ⟪f,f⟫ = 1) (hef : ⟪e,f⟫ = 0)
    (hx : InLens u v x) :
    Band A B ⟪e,x⟫ ⟪f,x⟫ |height e f x| := by
  obtain ⟨hu,hu₁,hu₂,hv₁,hv₂⟩ := hx
  have hsum : A * ⟪e,x⟫ = ⟪u,x⟫ + ⟪v,x⟫ := by
    rw [es, real_inner_smul_left, inner_add_left, mul_inv_cancel_left₀ hA.ne']
  have hdif : B * |⟪f,x⟫| = |⟪u,x⟫ - ⟪v,x⟫| := by
    rw [← abs_of_pos hB, ← abs_mul, fs, real_inner_smul_left, inner_sub_left,
      mul_inv_cancel_left₀ hB.ne']
  refine ⟨?_, abs_nonneg _, ?_⟩
  · rw [sq_abs, sq, sq, sq, ← frame he hf hef, real_inner_self_eq_norm_sq, hu, one_pow]
  · rw [hsum, hdif]
    rcases abs_cases (⟪u,x⟫ - ⟪v,x⟫) with h | h <;> rw [h.1] <;> constructor <;> linarith

private theorem same_sign (a b c : ℝ) : 0 ≤ a*b ∨ 0 ≤ a*c ∨ 0 ≤ b*c := by
  rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
      rcases le_total 0 c with hc | hc <;>
        first
        | exact Or.inl (mul_nonneg ha hb)
        | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hb)
        | exact Or.inr (Or.inl (mul_nonneg ha hc))
        | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos ha hc))
        | exact Or.inr (Or.inr (mul_nonneg hb hc))
        | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hb hc))

/-- Among three common neighbors, at least two are themselves contacts. -/
theorem three_common {u v x y z : V₃} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlo : 3/10 ≤ ⟪u,v⟫) (hhi : ⟪u,v⟫ ≤ 717/1000)
    (hx : InLens u v x) (hy : InLens u v y) (hz : InLens u v z) :
    3/10 < ⟪x,y⟫ ∨ 3/10 < ⟪x,z⟫ ∨ 3/10 < ⟪y,z⟫ := by
  let A := ‖u + v‖
  let B := ‖u - v‖
  have hA2 : A^2 = 2+2*⟪u,v⟫ := by
    rw [show A=‖u+v‖ from rfl, norm_add_sq_real, hu, hv]
    ring
  have hB2 : B^2 = 2-2*⟪u,v⟫ := by
    rw [show B=‖u-v‖ from rfl, norm_sub_sq_real, hu, hv]
    ring
  have hA : 0 < A := by nlinarith [show 0 ≤ A from norm_nonneg _]
  have hB : 0 < B := by nlinarith [show 0 ≤ B from norm_nonneg _]
  let e := A⁻¹ • (u + v)
  let f := B⁻¹ • (u - v)
  have he : ⟪e,e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show e=A⁻¹ • (u + v) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
    exact (congrArg (fun t : ℝ => t^2) (inv_mul_cancel₀ hA.ne')).trans (one_pow _)
  have hf : ⟪f,f⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show f=B⁻¹ • (u - v) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    exact (congrArg (fun t : ℝ => t^2) (inv_mul_cancel₀ hB.ne')).trans (one_pow _)
  have hef : ⟪e,f⟫ = 0 := by
    simp only [e,f,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,
      real_inner_self_eq_norm_sq,hu,hv,real_inner_comm u v]
    ring
  have same {p q : V₃} (hp : InLens u v p) (hq : InLens u v q)
      (hs : 0 ≤ height e f p * height e f q) : 3 / 10 < ⟪p,q⟫ := by
    have cp := toBand hA hB rfl rfl he hf hef hp
    have cq := toBand hA hB rfl rfl he hf hef hq
    have hd := band_distance hlo hhi hA.le hA2 hB.le hB2 cp cq
    rw [frame he hf hef, ← abs_of_nonneg hs, abs_mul]
    nlinarith only [cp.1, cq.1, hd]
  exact (same_sign (height e f x) (height e f y) (height e f z)).imp (same hx hy)
    (Or.imp (same hx hz) (same hy hz))

#print axioms three_common
end N16.Graph
