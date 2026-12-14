module

public import N16.Separation.BigKernel
public import N16.Separation.Identity
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Injective integer identities with a low-degree parameter
-/

@[expose] public section

namespace N16.Separation.Expr

open CAP.Wsos MvPolynomial

def wide (w : ℕ) : CAP.Wsos.Params :=
  ⟨w, 51, 2601, 130051, 50, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem wide_layout (w : ℕ) : LayoutInj (wide w).D (wide w).k1 (wide w).k2 := by
  change LayoutInj 50 51 2601
  intro a b c a' b' c' h h' he
  have e : a + 51 * (b + 51 * c) = a' + 51 * (b' + 51 * c') := by omega
  have ea := congrArg (· % 51) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : a < 51),
    Nat.mod_eq_of_lt (by omega : a' < 51)] at ea
  have f : b + 51 * c = b' + 51 * c' := by omega
  have eb := congrArg (· % 51) f
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b < 51),
    Nat.mod_eq_of_lt (by omega : b' < 51)] at eb
  exact ⟨ea, eb, by omega⟩

theorem encoded_wide (w : ℕ) (e : Expr) :
    ev (wide w) e.poly = ((e.pack w).1 : ℤ) - (e.pack w).2 := by
  have hx (i : Fin 3) : ev (wide w) (X i) = kpt (wide w) i := by simp [ev]
  induction e with
  | num n => simp [poly, pack, ev]
  | u | v | t =>
    simp only [poly, pack, hx, Nat.one_shiftLeft, Nat.cast_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  | plus a b ha hb =>
    rw [poly, map_add, ha, hb, pack]
    simp only [Nat.add_eq, Nat.cast_add]
    ring
  | minus a b ha hb =>
    rw [poly, map_sub, ha, hb, pack]
    simp only [Nat.add_eq, Nat.cast_add]
    ring
  | times a b ha hb =>
    rw [poly, map_mul, ha, hb, pack]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    ring

theorem substT_value (e : Expr) (x y : ℝ) (a : ℕ) :
    (e.substT a).value x y 0 = e.value x y a := by
  induction e <;> simp only [substT, value, *]

theorem zeroAt_sound {w a : ℕ} {e : Expr} (he : e.zeroAt w a = true) (x y : ℝ) :
    e.value x y a = 0 := by
  simp only [zeroAt, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft] at he
  obtain ⟨⟨⟨hw,hd⟩,hb⟩,hc⟩ := he
  have h0 : ev (wide w) (e.substT a).poly = 0 := by
    rw [encoded_wide, Nat.eq_of_beq_eq_true hc, sub_self]
  have hzero : (e.substT a).poly = 0 := kron_zero (wide w) (wide_layout w)
    (by change 1 ≤ 51; decide) (by change 51 ≤ 2601; decide)
    (by change 2601*50 < 130051; decide) hw ((e.substT a).bounded.mono le_rfl hd) hb (by rw [h0])
  rw [← substT_value, ← poly_value, hzero, map_zero]

end N16.Separation.Expr

namespace N16.Separation.Expr
open Polynomial

noncomputable def parameter (x y : ℝ) : Expr → Polynomial ℝ
  | num n => C n
  | u => C x
  | v => C y
  | t => X
  | plus a b => parameter x y a + parameter x y b
  | minus a b => parameter x y a - parameter x y b
  | times a b => parameter x y a * parameter x y b

theorem parameter_eval (x y z : ℝ) (e : Expr) :
    (e.parameter x y).eval z = e.value x y z := by
  induction e <;> simp only [parameter, value, eval_add, eval_mul, eval_sub, eval_C, eval_X, *]

theorem parameter_deg (x y : ℝ) (e : Expr) : (e.parameter x y).natDegree ≤ e.tdeg := by
  induction e with
  | num n | u | v | t => simp [parameter,tdeg]
  | plus a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | minus a b ha hb => exact (natDegree_sub_le _ _).trans (max_le_max ha hb)
  | times a b ha hb => exact (natDegree_mul_le).trans (Nat.add_le_add ha hb)

theorem identity_sound {w n : ℕ} {e : Expr} (h : e.identity w n = true) (x y z : ℝ) :
    e.value x y z = 0 := by
  simp only [identity, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range] at h
  have hi : Function.Injective (fun i : Fin n => (i.val : ℝ)) := by
    intro i j he
    exact Fin.ext (Nat.cast_injective (R := ℝ) he)
  have hz : e.parameter x y = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    hi (fun i => (parameter_eval _ _ _ _).trans (zeroAt_sound (h.2 i.val i.isLt) _ _))
      (by rw [Fintype.card_fin]; exact (parameter_deg x y e).trans_lt h.1)
  rw [← parameter_eval, hz, eval_zero]

end N16.Separation.Expr
