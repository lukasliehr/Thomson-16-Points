module

public import N16.Separation.Square
public import N16.Separation.Modal

/-!
# Removing the square roots from the pair completion
-/

@[expose] public section

namespace N16.Separation

open N11.Circ

noncomputable def Cq (x w : ℝ) (k : ℕ) := (circ x w k).1

theorem Cq_two (x w : ℝ) (k : ℕ) :
    Cq x w (k+2) = 2*x*Cq x w (k+1) - w*Cq x w k := rfl

theorem Cq_scale (x w d : ℝ) (k : ℕ) :
    Cq (d*x) (d^2*w) k = d^k * Cq x w k := by
  induction k using Nat.twoStepInduction with
  | zero => change (1:ℝ) = d^0*1; ring
  | one => change d*x = d^1*x; ring
  | more n hn hs =>
    rw [Cq_two, hn, hs, Cq_two]
    ring

theorem Cq_double (x w : ℝ) (k : ℕ) :
    Cq (2*x^2-w) (w^2) k = Cq x w (2*k) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => change 2*x^2-w = 2*x*x-w*1; ring
  | more n hn hs =>
    rw [Cq_two, hn, hs, show 2*(n+2) = 2*n+2+2 by omega, show 2*(n+1)=2*n+2 by omega]
    rw [Cq_two x w (2*n+2), Cq_two x w (2*n+1), Cq_two x w (2*n)]
    ring

namespace Expr

theorem power_value (x y z : ℝ) (a : Expr) (k : ℕ) :
    (power a k).value x y z = (a.value x y z)^k := by
  induction k with
  | zero => simp [power, value]
  | succ k ih => rw [power,value,ih,pow_succ]

theorem rq_value (x y z : ℝ) (a b : Expr) (k : ℕ) :
    ((rq a b k).1.value x y z, (rq a b k).2.value x y z) =
      circ (a.value x y z) (b.value x y z) k := by
  induction k with
  | zero => simp [rq, circ, value]
  | succ k ih =>
    rw [circ, ← ih]
    simp only [rq, value, Nat.cast_ofNat]

theorem hom_value (x y z : ℝ) (a p : Expr) (u R : ℝ)
    (ha : a.value x y z = R*u) (hp : p.value x y z = R^2) (cs : List Signed) :
    (hom a p cs).value x y z =
      R^(2*(cs.length-1)) * univariate u (pad cs) := by
  induction cs with
  | nil => simp [hom, value, pad, univariate]
  | cons c cs ih =>
    cases cs with
    | nil => simp [hom, coeff, value, pad, univariate]
    | cons b cs =>
      rw [hom, value, value, power_value, hp, value, value, ha, ih]
      simp only [pad, univariate]
      simp only [coeff,value,List.length_cons,Nat.add_sub_cancel,Nat.cast_zero]
      rw [Nat.mul_succ, pow_add]
      ring

end Expr

end N16.Separation
