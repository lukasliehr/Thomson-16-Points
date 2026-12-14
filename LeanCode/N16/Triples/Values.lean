module
public import N16.Triples.Rooted

/-! # The real functions tested by the polynomial forms -/
@[expose] public section
namespace N16.Triples
open Finset
open N16.Separation (Expr univariate horner_value)
set_option maxHeartbeats 1500000
noncomputable section

def Series.real (p : Series) (u : ℝ) : ℝ := univariate u p.cs / p.d.succ
def num (v : ℕ × ℕ) : ℝ := (v.1:ℝ) - v.2
def unit (v : ℕ × ℕ) : ℝ := num v / 2^48

theorem series_val (p : Series) (x y z : ℝ) (u : Expr) :
    (p.eval u).val x y z = p.real (u.value x y z) := by
  rw [Series.eval,Fr.val_ratio _ _ _ _ (Nat.succ_pos _),horner_value]
  rfl

theorem Fr.val_integral (x y z : ℝ) (p : Expr) :
    (Fr.integral p).val x y z = p.value x y z := by simp [Fr.val,Fr.integral,Fr.den]

theorem val_signed (x y z : ℝ) (a : ℕ × ℕ) :
    (signed a (Nat.pred (2^48))).val x y z = unit a := by
  rw [signed, Fr.val_ratio _ _ _ _ (Nat.succ_pos _), Nat.succ_pred_eq_of_pos (by decide)]
  simp only [Expr.coeff,Expr.value,unit,num,Nat.cast_pow,Nat.cast_ofNat]

theorem input_val (s : Zone) (a : ℕ) (u : Expr) (x y z : ℝ) :
    (input s a u).dot.val x y z = s.point (u.value x y z) := by
  unfold input
  dsimp only
  rw [Fr.val_ratio _ _ _ _ (by decide),Zone.code_value]
  push_cast
  ring

private theorem hornerZ_val (Z : Legendre.Blocks) (a b : ℕ) (u : Fr)
    (x y z : ℝ) (d : ℕ) (hd : d ≤ 13) :
    (twiceZ.horner Z a b u d).val x y z =
    ∑ i ∈ range d, ((Legendre.pos Z a b (13-d+i) : ℝ) - Legendre.neg Z a b (13-d+i)) *
      (u.val x y z)^i := by
  induction d with
  | zero => simp [twiceZ.horner, Fr.val_zero]
  | succ d ih =>
    rw [twiceZ.horner,Fr.val_add,Fr.val_integral,Fr.val_mul,ih (by omega),
      sum_range_succ',mul_sum]
    simp only [Expr.coeff,Expr.value,pow_zero,mul_one,add_zero,Nat.sub_eq]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show 13-(d+1)+(i+1)=13-d+i by omega,pow_succ]
    ring
    rw [show 12-d=13-(d+1) by omega]

theorem twiceZ_val (Z : Legendre.Blocks) (a b : ℕ) (u : Fr) (x y z : ℝ) :
    (twiceZ Z a b u).val x y z = 2 * (Legendre.kernel Z a b (u.val x y z) / 2^96) := by
  rw [twiceZ, Fr.val_div _ _ _ _ (by decide),hornerZ_val _ _ _ _ _ _ _ _ le_rfl]
  simp only [Nat.sub_self, zero_add]
  rw [Legendre.coefficient_identity,Legendre.kernel]
  push_cast
  ring

def Radial.st (r : Radial) (u : ℝ) := univariate u r.terms / 2^48

theorem Radial.st_val (r : Radial) (a : Expr) (x y z : ℝ) :
    (r.multiplier a).val x y z = r.st (a.value x y z) := by
  rw [Radial.multiplier,Fr.val_ratio _ _ _ _ (by decide),horner_value]
  norm_num [Radial.st]

def Radial.term (r s : Radial) (u v a b c : ℝ) : ℝ :=
  (c-a*b) * r.st u * s.slope.real v - r.limit * (s.error:ℝ) / 2^96

theorem adjust_val (r s : Radial) (a b : Arg) (w : Fr) (x y z : ℝ) :
    (adjust r s a b w).val x y z =
      r.term s (a.arg.value x y z) (b.arg.value x y z) (a.dot.val x y z)
        (b.dot.val x y z) (w.val x y z) := by
  simp only [adjust,Fr.val_sub,Fr.val_mul,Radial.st_val,series_val,Radial.term]
  rw [Fr.val_ratio _ _ _ _ (by decide)]
  norm_num [Expr.value]

def squares (cs : List Digits) (u : ℝ) : ℝ :=
  (cs.map fun c => (univariate u c / 2^48)^2).sum

theorem squares_nonneg (cs : List Digits) (u : ℝ) : 0 ≤ squares cs u := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  exact sq_nonneg _

theorem multiplier_val (cs : List Digits) (u : Expr) (x y z : ℝ) :
    (multiplier cs u).val x y z = squares cs (u.value x y z) := by
  simp only [multiplier,Fr.val_total,List.map_map,Function.comp_def,Fr.val_sq,squares]
  simp only [Fr.val_ratio x y z _ (by decide : 0 < 2^48),horner_value,Nat.cast_pow,Nat.cast_ofNat]

end
end N16.Triples
