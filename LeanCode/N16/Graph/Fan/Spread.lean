module
public import N16.Graph.Fan.Positions

/-! # Lifting a Boolean function on a small link to all incoming rows

A bit in a truth table is indexed by a row. A copy operation reads one
coordinate from another position of the row. Processing the increasing
positions backwards keeps the coordinates still needed intact.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP
set_option maxHeartbeats 1500000

def replace (m i : ℕ) (b : Bool) :=
  2^(i+1)*(m/2^(i+1)) + (m%2^i + cond b (2^i) 0)

theorem replace_bit (m i : ℕ) (b : Bool) (k : ℕ) :
    tbit (replace m i b) k = if k=i then b else tbit m k := by
  have lt := Nat.mod_lt m (Nat.two_pow_pos i)
  have low : m%2^i + cond b (2^i) 0 < 2^(i+1) := by
    rw [pow_succ]
    cases b <;> simp only [cond_true,cond_false] <;> omega
  rw [tbit_eq_testBit,replace,Nat.testBit_two_pow_mul_add _ low]
  by_cases hi : k < i+1
  · rw [if_pos hi]
    have eq : m%2^i + cond b (2^i) 0 = 2^i * b.toNat + m%2^i := by
      cases b <;> simp [add_comm]
    rw [eq,Nat.testBit_two_pow_mul_add _ lt]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
    · rw [if_pos l,if_neg l.ne,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,tbit_eq_testBit]
    · rw [if_neg (lt_irrefl _),if_pos rfl,Nat.sub_self]
      cases b <;> rfl
  · rw [if_neg hi,if_neg (by omega : k≠i),Nat.testBit_div_two_pow,
      Nat.sub_add_cancel (by omega),tbit_eq_testBit]

theorem replace_same (m i : ℕ) : replace m i (tbit m i) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [←tbit_eq_testBit,replace_bit,←tbit_eq_testBit]
  split <;> simp_all

theorem replace_lt {m i n : ℕ} (hm : m < pow n) (hi : i < n) (b : Bool) :
    replace m i b < pow n := by
  have h : replace m i b ≤ pow n - 1 := by
    apply Nat.le_of_testBit
    intro k hk
    rw [pow_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
    by_contra! h
    rw [←tbit_eq_testBit,replace_bit,if_neg (by omega : k≠i),tbit_eq_testBit,
      Nat.testBit_lt_two_pow (hm.trans_le (by rw [pow_eq];exact Nat.pow_le_pow_right (by decide) h))] at hk
    contradiction
  have hp : 0 < pow n := by rw [pow_eq]; positivity
  omega

def copy (n i j D : ℕ) : ℕ :=
  let high := Nat.land D (stripe i n)
  let low := Nat.xor D high
  Nat.lor (without (Nat.lor low (Nat.shiftLeft low (pow i))) (stripe j n))
    (Nat.land (Nat.lor high (Nat.shiftRight high (pow i))) (stripe j n))

theorem copied {n i j D r : ℕ} (hi : i < n) (hj : j < n) (hr : r < pow n)
    (ht : tbit D (replace r i (tbit r j)) = true) : tbit (copy n i j D) r = true := by
  let high := D &&& stripe i n
  let low := D ^^^ high
  have sign : replace r i true = replace r i false + pow i := by
    simp [replace,pow_eq,add_assoc]
  have hhi (q : ℕ) (hq : q < pow n) :
      tbit high q = (tbit D q && tbit q i) := by
    unfold high
    rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,
      ←tbit_eq_testBit,stripe_spec _ _ _ hi hq]
  have hlo (q : ℕ) (hq : q < pow n) :
      tbit low q = (tbit D q && !(tbit q i)) := by
    change tbit (D ^^^ high) q = _
    rw [tbit_eq_testBit,Nat.testBit_xor,←tbit_eq_testBit,←tbit_eq_testBit,hhi _ hq]
    cases tbit D q <;> cases tbit q i <;> rfl
  change tbit (without (low ||| (low <<< pow i)) (stripe j n) |||
    ((high ||| (high >>> pow i)) &&& stripe j n)) r = true
  rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true]
  cases e : tbit r j
  · left
    rw [←tbit_eq_testBit,without_bit,stripe_spec _ _ _ hj hr,e]
    rw [e] at ht
    have hl := hlo (replace r i false) (replace_lt hr hi false)
    rw [ht,replace_bit,if_pos rfl] at hl
    have u : tbit low (replace r i false) = true := hl
    rw [tbit_eq_testBit] at u
    rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true]
    refine ⟨?_,rfl⟩
    have es := replace_same r i
    cases t : tbit r i
    · rw [t] at es
      rw [es] at u
      exact .inl u
    · rw [t,sign] at es
      right
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : r ≥ pow i), Bool.true_and,
        show r-pow i = replace r i false by omega]
      exact u
  · right
    rw [Nat.testBit_and,←tbit_eq_testBit (stripe j n),stripe_spec _ _ _ hj hr,e,
      Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
    rw [e] at ht
    have hl := hhi (replace r i true) (replace_lt hr hi true)
    rw [ht,replace_bit,if_pos rfl] at hl
    have u : tbit high (replace r i true) = true := hl
    rw [tbit_eq_testBit] at u
    have es := replace_same r i
    cases t : tbit r i
    · rw [t] at es
      right
      rw [Nat.testBit_shiftRight,show pow i+r=replace r i true by omega]
      exact u
    · rw [t] at es
      rw [es] at u
      exact .inl u

end N16.Graph.Fan
