module
public import N16.NetLink.Sound
public import N16.NetLink.ExprKernel
public import N16.Separation.Identity

/-! # A net witness for an expression with bounded coordinate degrees -/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos MvPolynomial
open N16.Separation (Expr)

theorem eval_code (P : Params) (e : Expr) : ev P e.poly = value (evalCode P e) := by
  have hx (i : Fin 3) : ev P (X i) = kpt P i := by simp [ev]
  induction e with
  | num n => simp [Expr.poly,evalCode,value,ev]
  | u | v | t =>
    simp only [Expr.poly, evalCode, value,hx, shl_one,Nat.cast_zero,sub_zero,
      Nat.cast_pow,Nat.cast_ofNat]
    rfl
  | plus a b ha hb =>
    rw [Expr.poly, map_add, ha, hb, evalCode, value_plus]
  | minus a b ha hb =>
    rw [Expr.poly, map_sub, ha, hb, evalCode, value_plus]
    unfold value
    dsimp only
    ring
  | times a b ha hb =>
    rw [Expr.poly, map_mul, ha, hb, evalCode]
    simp only [value,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul]
    ring

theorem enc_rep (P : Params) (e : Expr) : Rep P (enc P e) e.poly := by
  let v := evalCode P e
  have h := Rep.land (mod_of P)
    (Rep.subM (mod_of P) (Rep.natCast (P := P) v.1) (Rep.natCast v.2))
  unfold Rep at h ⊢
  rw [map_sub,show ∀ z : ℤ, ev P (C z) = z from fun z => by simp [ev]] at h
  simp only [ev,eval_C] at h
  rw [eval_code]
  exact h

theorem degree (a : Fin 3) (e : Expr) : degreeOf a e.poly ≤ extent a e := by
  induction e with
  | num n => rw [Expr.poly,extent,degreeOf_C]
  | u | v | t => fin_cases a <;> simp [Expr.poly,extent,degreeOf_X] <;> decide
  | plus a b ha hb =>
    rw [Expr.poly,extent]
    exact (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  | minus a b ha hb =>
    rw [Expr.poly,extent]
    exact (degreeOf_sub_le _ _ _).trans (max_le_max ha hb)
  | times a b ha hb =>
    rw [Expr.poly,extent]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hb)

theorem lower_sound {P : Params} {Q : Net} {x K : ℕ} {R : Lift} {g : Bool} {e : Expr}
    (h : lower P Q x g e K R = true) (u v t : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (K:ℝ)*Separation.Net.net Q x g u v t ≤ e.value (2*u-1) (2*v-1) (2*t-1) := by
  simp only [lower,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,hc⟩ := h
  rw [←Expr.poly_value]
  refine bridge_coord (enc_rep P e) e.bounded ?_ hc u v t hu hu' hv hv' ht ht'
  intro i
  refine (degree i e).trans ?_
  fin_cases i
  · exact a
  · exact b
  · exact c

end N16.NetLink
