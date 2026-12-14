module

public import N16.Separation.Encoding
public import N11.ParallelResearch1.Circ.LP
public import CAP.Wsos.Kron
public import CAP.Wsos.Sound

/-!
# Soundness of the arithmetic expression checker

The three variables occupy base-33 positions, with 96 bits per slot.
The expression must have degree at most 32 and coefficient mass below
2^95. This allows the use of `CAP.Wsos.kron_zero` from the exact checker.
-/

@[expose] public section

namespace N16.Separation.Expr

open CAP.Wsos MvPolynomial

/-- Mathematical interpretation of a submitted arithmetic expression. -/
noncomputable def value (x y z : ℝ) : Expr → ℝ
  | num n => n
  | u => x
  | v => y
  | t => z
  | plus a b => value x y z a + value x y z b
  | minus a b => value x y z a - value x y z b
  | times a b => value x y z a * value x y z b

noncomputable def poly : Expr → Poly
  | num n => C (n : ℤ)
  | u => X 0
  | v => X 1
  | t => X 2
  | plus a b => poly a + poly b
  | minus a b => poly a - poly b
  | times a b => poly a * poly b

theorem poly_value (x y z : ℝ) (e : Expr) : rv x y z e.poly = e.value x y z := by
  induction e <;> simp only [poly, value, map_add, map_sub, map_mul, rv_natC, rv_X0, rv_X1, rv_X2, *]

theorem bounded (e : Expr) : Bd e.poly e.bound e.degree := by
  induction e with
  | num n => exact Bd.natCast n
  | u => exact Bd.X 0
  | v => exact Bd.X 1
  | t => exact Bd.X 2
  | plus a b ha hb =>
    exact (ha.mono le_rfl (le_max_left a.degree b.degree)).add
      (hb.mono le_rfl (le_max_right a.degree b.degree))
  | minus a b ha hb =>
    exact (ha.mono le_rfl (le_max_left a.degree b.degree)).sub
      (hb.mono le_rfl (le_max_right a.degree b.degree))
  | times a b ha hb => exact ha.mul hb

def params : CAP.Wsos.Params :=
  ⟨96, 33, 1089, 34849, 32, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem layout : LayoutInj params.D params.k1 params.k2 := by
  change LayoutInj 32 33 1089
  intro a b c a' b' c' h h' he
  have e : a + 33 * (b + 33 * c) = a' + 33 * (b' + 33 * c') := by omega
  have ea := congrArg (· % 33) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : a < 33),
    Nat.mod_eq_of_lt (by omega : a' < 33)] at ea
  have f : b + 33 * c = b' + 33 * c' := by omega
  have eb := congrArg (· % 33) f
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b < 33),
    Nat.mod_eq_of_lt (by omega : b' < 33)] at eb
  exact ⟨ea, eb, by omega⟩

private theorem ev_x (i : Fin 3) : ev params (X i) = kpt params i := by simp [ev]

theorem encoded (e : Expr) : ev params e.poly = (e.code.1 : ℤ) - e.code.2 := by
  induction e with
  | num n => simp [poly, code, ev]
  | u | v | t =>
    simp only [poly, code, ev_x, Nat.one_shiftLeft, Nat.cast_zero, sub_zero, Nat.cast_pow,
      Nat.cast_ofNat]
    rfl
  | plus a b ha hb =>
    rw [poly, map_add, ha, hb, code]
    simp only [Nat.add_eq, Nat.cast_add]
    ring
  | minus a b ha hb =>
    rw [poly, map_sub, ha, hb, code]
    simp only [Nat.add_eq, Nat.cast_add]
    ring
  | times a b ha hb =>
    rw [poly, map_mul, ha, hb, code]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    ring

/-- A successful check is an identity of polynomials, with no restriction
on the three real inputs. -/
theorem check_sound {e : Expr} (he : e.check = true) (x y z : ℝ) : e.value x y z = 0 := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft] at he
  obtain ⟨⟨hd,hb⟩,hc⟩ := he
  have h0 : ev params e.poly = 0 := by
    rw [encoded, Nat.eq_of_beq_eq_true hc, sub_self]
  have hzero : e.poly = 0 := kron_zero params layout (by decide) (by decide)
    (by decide) (by decide) (e.bounded.mono le_rfl hd) hb (by rw [h0])
  rw [← poly_value, hzero, map_zero]

end N16.Separation.Expr
