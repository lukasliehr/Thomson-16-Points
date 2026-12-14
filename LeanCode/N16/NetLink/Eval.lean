module
public import N16.NetLink.Kernel
public import N16.Separation.Net.Sound
public import CAP.Wsos.Sound

/-! # Exact signed evaluation of the tensor in the centred basis -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos Finset MvPolynomial
open N16.Separation.Net (index)
noncomputable section

def value (x : Signed) : ℤ := x.1 - (x.2 : ℤ)

theorem value_plus (x y : Signed) : value (plus x y) = value x + value y := by
  change ((x.1 + y.1 : ℕ):ℤ) - ((x.2 + y.2 : ℕ):ℤ) = _
  unfold value
  push_cast
  ring

theorem value_scale (n : ℕ) (x : Signed) : value (scale n x) = n * value x := by
  change ((n*x.1 : ℕ):ℤ) - ((n*x.2 : ℕ):ℤ) = _
  unfold value
  push_cast
  ring

theorem value_acc (a : ℕ → Signed) (n : ℕ) :
    value (accumulate a n) = ∑ i ∈ range n, value (a i) := by
  induction n with
  | zero => simp [accumulate,value]
  | succ n ih =>
    rw [sum_range_succ,←ih,←value_plus]
    rfl

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ,←ih,mul_comm]
    rfl

theorem bin_eq {d i : ℕ} (hi : i ≤ d) : bin d i = d.choose i := by
  rw [Nat.choose_eq_factorial_div_factorial hi]
  unfold bin
  simp only [fact_eq]
  rfl

def basisV {R : Type} [CommRing R] (d i : ℕ) (z : R) : R :=
  (d.choose i : R) * (1+z)^i * (1-z)^(d-i)

theorem value_basis (s d i : ℕ) (hi : i ≤ d) (x : Signed) :
    value (basis d s i x) = basisV d i (2^s:ℤ) * value x := by
  have two : 1 ≤ 2^s := Nat.one_le_two_pow
  have e : (1:ℤ)-2^s = -(2^s-1 : ℤ) := by ring
  unfold basis basisV
  dsimp only
  rw [value_scale,bin_eq hi,show Nat.shiftLeft 1 s = 2^s from Nat.one_shiftLeft s]
  change ((d.choose i * ((1+2^s)^i * (2^s-1)^(d-i)) : ℕ):ℤ) *
    value (cond (Nat.beq ((d-i)%2) 0) x (x.2,x.1)) = _
  rw [e]
  push_cast [Nat.cast_sub two]
  cases h : Nat.beq ((d-i)%2) 0
  · have odd : Odd (d-i) := Nat.not_even_iff_odd.mp (by
      rw [Nat.even_iff]
      intro a
      rw [a,Nat.beq_refl] at h
      contradiction)
    rw [cond_false,odd.neg_pow]
    unfold value
    dsimp only
    ring
  · have evn := Nat.even_iff.mpr (Nat.eq_of_beq_eq_true h)
    rw [cond_true,evn.neg_pow]
    ring

theorem value_line (d s : ℕ) (a : ℕ → Signed) :
    value (line d s a) = ∑ i ∈ range (d+1), basisV d i (2^s:ℤ) * value (a i) := by
  rw [line,value_acc]
  exact sum_congr rfl fun i hi => value_basis _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hi)) _

theorem split_slot (w m x i j : ℕ) (hi : i < m) :
    slot w (slot (w*m) x j) i = slot w x (m*j+i) := by
  rw [slot_eq (w*m),slot_mod _ _ _ _ hi,mul_assoc,slot_div]

def digit (Q : Net) (x : ℕ) (g : Bool) (i j k : ℕ) :=
  slot Q.w x ((cond g Q.count 0)+index Q i j k)

def integer (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) (i j k : ℕ) : ℤ :=
  (R.A:ℤ)*K*((digit Q x g i j k:ℤ) - Q.bias) + slot R.bits R.rem (index Q i j k)

theorem split_three (Q : Net) (w v i j k : ℕ) (hi : i ≤ Q.d) (hj : j ≤ Q.d) :
    slot w (slot (w*Q.size) (slot (w*(Q.size*Q.size)) v k) j) i =
      slot w v (index Q i j k) := by
  have ii : i < Q.size := Nat.lt_succ_iff.mpr hi
  have jj : j < Q.size := Nat.lt_succ_iff.mpr hj
  rw [split_slot _ _ _ _ _ ii,split_slot]
  · unfold index
    congr 1
    ring
  · rw [add_comm]
    exact Separation.Net.pair_lt ii jj

theorem value_cube (P : Params) (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) :
    value (cube P Q x g K R) =
      ∑ k ∈ range (Q.d+1), basisV Q.d k (2^(P.W*P.k2) : ℤ) *
        ∑ j ∈ range (Q.d+1), basisV Q.d j (2^(P.W*P.k1) : ℤ) *
          ∑ i ∈ range (Q.d+1), basisV Q.d i (2^P.W : ℤ) * integer Q x g K R i j k := by
  unfold cube
  rw [value_line]
  refine sum_congr rfl fun k hk => congrArg (basisV Q.d k (2^(P.W*P.k2):ℤ) * ·) ?_
  unfold plane
  rw [value_line]
  refine sum_congr rfl fun j hj => congrArg (basisV Q.d j (2^(P.W*P.k1):ℤ) * ·) ?_
  unfold row
  rw [value_line]
  refine sum_congr rfl fun i hi => congrArg (basisV Q.d i (2^P.W:ℤ) * ·) ?_
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  let t := Q.size*Q.size
  change value (control Q K R.A
    (slot R.bits (slot (R.bits*Q.size) (slot (R.bits*t) R.rem k) j) i)
    (slot Q.w (slot (Q.w*Q.size) (slot (Q.w*t) (slot (Q.w*Q.count) x (cond g 1 0)) k) j) i)) = _
  unfold t
  rw [split_three Q _ _ _ _ _ hi' hj',split_three Q _ _ _ _ _ hi' hj',
    split_slot _ _ _ _ _ (Separation.Net.index_lt hi' hj' hk')]
  have en : Q.count * (cond g 1 0) = cond g Q.count 0 := by cases g <;> simp
  rw [en]
  change ((R.A*K*digit Q x g i j k + slot R.bits R.rem (index Q i j k) : ℕ):ℤ) -
    ((R.A*K*Q.bias : ℕ):ℤ) = _
  unfold integer
  push_cast
  ring

def form (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) : Poly :=
  ∑ k ∈ range (Q.d+1), basisV Q.d k (X 2) *
    ∑ j ∈ range (Q.d+1), basisV Q.d j (X 1) *
      ∑ i ∈ range (Q.d+1), basisV Q.d i (X 0) * C (integer Q x g K R i j k)

theorem ev_form (P : Params) (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) :
    ev P (form Q x g K R) = value (cube P Q x g K R) := by
  rw [value_cube]
  simp only [form,basisV,ev,map_sum,map_mul,map_add,map_natCast,map_sub,map_one,map_pow,eval_X,eval_C]
  rfl

end
end N16.NetLink
