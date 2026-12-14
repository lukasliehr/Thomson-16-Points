module
public import N16.Triples.Region

/-! # Exact arithmetic for expressions in the three coordinates

Coefficients are kept integral inside an expression. The denominator
minus one is stored, so a submitted expression always has a positive
denominator. Addition uses a common multiple of the two denominators.
-/
@[expose] public section
namespace N16.Triples
open N16.Separation (Expr)
set_option maxHeartbeats 1500000

structure Fr where
  num : Expr
  pred : Nat

namespace Fr

def den (f : Fr) : Nat := f.pred.succ
def ratio (e : Expr) (d : Nat) : Fr := ⟨e,d.pred⟩
def integral (e : Expr) : Fr := ⟨e,0⟩
def nat (n : Nat) : Fr := integral (.num n)
def one : Fr := nat 1
def zero : Fr := nat 0

def common (a b : Fr) : Nat := a.den.lcm b.den
def scaleNum (a : Fr) (n : Nat) : Expr := .times (.num (Nat.div n a.den)) a.num

def add (a b : Fr) : Fr :=
  let n := common a b
  ratio (.plus (a.scaleNum n) (b.scaleNum n)) n
def sub (a b : Fr) : Fr :=
  let n := common a b
  ratio (.minus (a.scaleNum n) (b.scaleNum n)) n
def mul (a b : Fr) : Fr := ratio (.times a.num b.num) (Nat.mul a.den b.den)
def div (a : Fr) (n : Nat) : Fr := ratio a.num (Nat.mul a.den n)
def sq (a : Fr) : Fr := a.mul a
def total : List Fr → Fr
  | [] => zero
  | a :: l => add a (total l)

noncomputable def val (f : Fr) (x y z : ℝ) : ℝ := f.num.value x y z / f.den

theorem den_pos (f : Fr) : 0 < f.den := Nat.succ_pos _
theorem common_pos (a b : Fr) : 0 < common a b := Nat.lcm_pos a.den_pos b.den_pos

variable (x y z : ℝ)

theorem val_ratio (e : Expr) {d : ℕ} (h : 0 < d) :
    (ratio e d).val x y z = e.value x y z / d := by
  simp only [val,ratio,den,Nat.succ_pred_eq_of_pos h]

theorem val_nat (n : ℕ) : (nat n).val x y z = n := by
  simp [val,den,nat,integral,Expr.value]
theorem val_one : one.val x y z = 1 := by rw [one,val_nat,Nat.cast_one]
theorem val_zero : zero.val x y z = 0 := by rw [zero,val_nat,Nat.cast_zero]

theorem scaled (a : Fr) {n : ℕ} (h : a.den ∣ n) :
    (a.scaleNum n).value x y z = n * a.val x y z := by
  have hp : (0:ℝ) < a.den := Nat.cast_pos.mpr a.den_pos
  have e : ((n / a.den : ℕ):ℝ)*a.den = n := by exact_mod_cast Nat.div_mul_cancel h
  change ((n / a.den : ℕ):ℝ)*a.num.value x y z = n * (a.num.value x y z / a.den)
  rw [←mul_div_assoc,eq_div_iff hp.ne',mul_right_comm,e]

theorem val_add (a b : Fr) : (a.add b).val x y z = a.val x y z + b.val x y z := by
  unfold add
  rw [val_ratio _ _ _ _ (common_pos a b),Expr.value,scaled x y z a (n := common a b) (Nat.dvd_lcm_left _ _),
    scaled x y z b (n := common a b) (Nat.dvd_lcm_right _ _)]
  rw [←mul_add,mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr (common_pos a b)))]

theorem val_sub (a b : Fr) : (a.sub b).val x y z = a.val x y z - b.val x y z := by
  unfold sub
  rw [val_ratio _ _ _ _ (common_pos a b),Expr.value,scaled x y z a (n := common a b) (Nat.dvd_lcm_left _ _),
    scaled x y z b (n := common a b) (Nat.dvd_lcm_right _ _)]
  rw [←mul_sub,mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr (common_pos a b)))]

theorem val_mul (a b : Fr) : (a.mul b).val x y z = a.val x y z * b.val x y z := by
  unfold mul
  rw [Nat.mul_eq,val_ratio _ _ _ _ (Nat.mul_pos a.den_pos b.den_pos),Expr.value,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem val_sq (a : Fr) : a.sq.val x y z = a.val x y z ^ 2 := by rw [sq,val_mul,pow_two]

theorem val_div (a : Fr) {n : ℕ} (h : 0 < n) :
    (a.div n).val x y z = a.val x y z / n := by
  rw [div,Nat.mul_eq,val_ratio _ _ _ _ (Nat.mul_pos a.den_pos h),Nat.cast_mul,←div_div]
  rfl

theorem val_total (l : List Fr) :
    (total l).val x y z = (l.map (fun q => q.val x y z)).sum := by
  induction l with
  | nil => simp [total,val_zero]
  | cons a l ih => simp only [total,val_add,ih,List.map_cons,List.sum_cons]

end Fr

noncomputable def ready (W : Witness) (total : ℕ) (e : Fr) : Bool :=
  Nat.blt 0 total && Nat.beq (Nat.mod total e.den) 0 && W.matchesExpr (e.scaleNum total)

theorem ready_nonneg {W : Witness} {D : ℕ} {e : Fr} {x y z : ℝ}
    (h : ready W D e = true)
    (test : ∀ {p : Expr}, W.matchesExpr p = true → 0 ≤ p.value x y z) :
    0 ≤ e.val x y z := by
  simp only [ready,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  have ht := test h.2
  rw [Fr.scaled _ _ _ e (Nat.dvd_of_mod_eq_zero h.1.2)] at ht
  exact nonneg_of_mul_nonneg_right ht (Nat.cast_pos.mpr h.1.1)

end N16.Triples
