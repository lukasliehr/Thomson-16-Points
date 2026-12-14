module
public import N16.Graph.Sectors.Regions

/-!
# Parity of intersections with the two edges of a quadrant

Project a segment onto a plane where the two sides from the pole are
the positive coordinate axes. The two endpoint flags use the signs
on the open segment immediately after leaving an endpoint.
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors
open Classical

def flag (p : Prop) : Bit := if p then 1 else 0

@[simp] theorem flag_false : flag False = 0 := if_neg id
@[simp] theorem flag_true : flag True = 1 := if_pos trivial

def NextPos (a b : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < b)

def axis (a b c d : ℝ) : Prop :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p*a + q*c = 0 ∧ 0 < p*b + q*d

theorem axis_iff (a b c d : ℝ) (ne : a*d-b*c ≠ 0) :
    axis a b c d ↔
      (0 < a ∧ c < 0 ∧ 0 < a*d-b*c) ∨ (a < 0 ∧ 0 < c ∧ a*d-b*c < 0) := by
  constructor
  · rintro ⟨p,q,hp,hq,h₀,h₁⟩
    have e : q*(a*d-b*c)=a*(p*b+q*d) := by linear_combination -b*h₀
    rcases lt_trichotomy 0 a with ha|ha|ha
    · left
      refine ⟨ha,?_,pos_of_mul_pos_right (e.symm ▸ mul_pos ha h₁) hq.le⟩
      exact neg_of_mul_neg_right (show q*c < 0 by linarith [mul_pos hp ha]) hq.le
    · subst a
      simp only [mul_zero,zero_add] at h₀
      have hc := (mul_eq_zero.mp h₀).resolve_left hq.ne'
      subst c
      simp at ne
    · right
      refine ⟨ha,?_,neg_of_mul_neg_right (e.symm ▸ mul_neg_of_neg_of_pos ha h₁) hq.le⟩
      exact pos_of_mul_pos_right (show 0 < q*c by linarith [mul_neg_of_pos_of_neg hp ha]) hq.le
  · rintro (⟨ha,hc,h⟩|⟨ha,hc,h⟩)
    · exact ⟨-c,a,neg_pos.mpr hc,ha,by ring,by linarith⟩
    · exact ⟨c,-a,hc,neg_pos.mpr ha,by ring,by linarith⟩

private def sign (a : ℝ) : Fin 3 := if a < 0 then 0 else if a = 0 then 1 else 2

private theorem sign_lt (a : ℝ) : sign a = 0 ↔ a < 0 := by
  unfold sign; split_ifs <;> simp_all
private theorem sign_eq (a : ℝ) : sign a = 1 ↔ a = 0 := by
  unfold sign; split_ifs <;> simp_all; linarith
private theorem sign_gt (a : ℝ) : sign a = 2 ↔ 0 < a := by
  unfold sign; split_ifs <;> simp_all <;> first | linarith | exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))

private def posSide (a b : Fin 3) : Prop := a = 2 ∨ a = 1 ∧ b = 2
private def posMul (a b : Fin 3) : Prop := a = 2 ∧ b = 2 ∨ a = 0 ∧ b = 0
private def negMul (a b : Fin 3) : Prop := a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2

private instance decPos (a b : Fin 3) : Decidable (posSide a b) := by unfold posSide; infer_instance
private instance decPosMul (a b : Fin 3) : Decidable (posMul a b) := by unfold posMul; infer_instance
private instance decNegMul (a b : Fin 3) : Decidable (negMul a b) := by unfold negMul; infer_instance

private theorem sign_table :
    ∀ a b c d : Fin 3, posMul a d ∨ negMul b c →
      (((a = 2 ∧ c = 0) ↔ ¬ (b = 0 ∧ d = 2)) ↔
      ((posSide a c ∧ posSide b d) ↔ ¬(posSide c a ∧ posSide d b))) := by
  decide +kernel

private theorem xor_flag {a b c d : Prop} (h : (a ↔ ¬ b) ↔ (c ↔ ¬ d)) :
    flag a + flag b = flag c + flag d := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [twice]

private theorem axes_pos (a b c d : ℝ) (h : 0 < a*d-b*c) :
    flag (axis a b c d) + flag (axis b a d c) =
      flag (NextPos a c ∧ NextPos b d) + flag (NextPos c a ∧ NextPos d b) := by
  have signCase : posMul (sign a) (sign d) ∨ negMul (sign b) (sign c) := by
    simp only [posMul,negMul,sign_lt,sign_gt,← mul_pos_iff,← mul_neg_iff]
    by_cases ha : 0 < a*d
    · exact Or.inl ha
    · exact Or.inr (by linarith)
  have cond := sign_table _ _ _ _ signCase
  simp only [posSide,sign_lt,sign_gt,sign_eq] at cond
  have h' : b*c-a*d < 0 := by linarith
  simp only [axis_iff _ _ _ _ h.ne',axis_iff _ _ _ _ h'.ne,h,h.not_gt,h',h'.not_gt,and_true,and_false,or_false,false_or]
  exact xor_flag cond

theorem axes (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    flag (axis a b c d) + flag (axis b a d c) =
      flag (NextPos a c ∧ NextPos b d) + flag (NextPos c a ∧ NextPos d b) := by
  rcases h.lt_or_gt with h|h
  · rw [add_comm, @and_comm (NextPos a c), @and_comm (NextPos c a)]
    exact axes_pos b a d c (by linarith)
  · exact axes_pos a b c d h

end N16.Graph.Sectors
