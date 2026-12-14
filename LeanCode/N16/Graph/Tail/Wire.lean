module
public import N16.Graph.Tail.Lanes

/-!
# Parallel disjoint transpositions

A switch exchanges row pairs and the same column pairs of a Boolean
matrix. Its 16-bit control marks the lower endpoint of each transposition.
The two tests on the control check disjointness and range independently
of how the certificate was constructed.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def good (d r : ℕ) :=
  Nat.blt (Nat.shiftLeft r d) 65536 && Nat.beq (Nat.land r (Nat.shiftLeft r d)) 0

def step (d r i : ℕ) : ℕ :=
  if r.testBit i then i+d else if (r <<< d).testBit i then i-d else i

variable {d r i : ℕ}

theorem apart (h : good d r = true) (i : ℕ) (hl : r.testBit i = true) :
    (r <<< d).testBit i = false := by
  rw [good,Bool.and_eq_true] at h
  have eq : r &&& (r <<< d) = 0 := Nat.eq_of_beq_eq_true h.2
  have e := congrArg (fun x : ℕ => x.testBit i) eq
  simpa only [Nat.testBit_and,hl,Bool.true_and,Nat.zero_testBit] using e

theorem rise (h : good d r = true) (hl : r.testBit i = true) : i+d < 16 := by
  rw [good,Bool.and_eq_true] at h
  have lt : r <<< d < 2^16 := Nat.blt_eq.mp h.1
  by_contra! hge
  have e := Nat.testBit_lt_two_pow (lt.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : i+d ≥ d),Nat.add_sub_cancel,hl] at e
  exact Bool.false_ne_true e.symm

theorem low_small (h : good d r = true) (hd : 0 < d) : r < 2^15 := by
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hh
  have := rise h hh
  omega

theorem step_lt (h : good d r = true) (hi : i < 16) : step d r i < 16 := by
  unfold step
  split_ifs with a
  · exact rise h a
  all_goals omega

theorem twice_step (h : good d r = true) (i : ℕ) : step d r (step d r i) = i := by
  by_cases a : r.testBit i = true
  · have hi : (r <<< d).testBit (i+d) = true := by
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : i+d ≥ d),Nat.add_sub_cancel,a]
      rfl
    have hn : r.testBit (i+d) ≠ true := fun hh => Bool.false_ne_true ((apart h _ hh).symm.trans hi)
    simp [step,a,hn,hi]
  by_cases b : (r <<< d).testBit i = true
  · have hb := b
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at hb
    simp [step,a,b,hb.2,Nat.sub_add_cancel hb.1]
  simp [step,a,b]

def switchPerm (h : good d r = true) : Equiv.Perm (Fin 16) where
  toFun i := ⟨step d r i,step_lt h i.isLt⟩
  invFun i := ⟨step d r i,step_lt h i.isLt⟩
  left_inv i := Fin.ext (twice_step h i)
  right_inv i := Fin.ext (twice_step h i)

def swap (x m k : ℕ) : ℕ :=
  let v := Nat.land m (Nat.xor x (Nat.shiftRight x k))
  Nat.xor x (Nat.xor v (Nat.shiftLeft v k))

theorem swap_bit (x m k i : ℕ) (sep : m.testBit i = true → (m <<< k).testBit i = false) :
    (swap x m k).testBit i = x.testBit (step k m i) := by
  let v := m &&& (x ^^^ (x >>> k))
  change (x ^^^ (v ^^^ (v <<< k))).testBit i = _
  unfold v step
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rw [Nat.testBit_shiftLeft] at sep
  by_cases h : k ≤ i
  · rw [decide_eq_true h,Bool.true_and,Bool.true_and]
    rw [decide_eq_true h,Bool.true_and] at sep
    rw [Nat.add_sub_of_le h,add_comm k i]
    cases a : m.testBit i <;> cases b : m.testBit (i-k) <;> simp [a,b] at sep ⊢
    cases x.testBit i <;> cases x.testBit (i-k) <;> rfl
  · rw [decide_eq_false h,Bool.false_and,Bool.false_and,add_comm k i]
    cases a : m.testBit i <;> simp

def down (r : ℕ) := Nat.land (Nat.mul r (ones 15 16)) (ones 16 16)

theorem down_slot (hr : r < 2^15) (hi : i < 16) :
    slot 16 (down r) i = one (r.testBit i) := by
  change slot 16 ((r * ones 15 16) &&& ones 16 16) i = _
  rw [slot_and,read_one hi]
  have e : (slot 16 (r * ones 15 16) i).testBit 0 = r.testBit i := by
    rw [test_slot _ _ (by decide : 0 < 16)]
    by_cases h : i < 15
    · rw [show 16*i+0=15*i+i by omega,← test_slot _ _ h,ones_eq _ _ (by decide),
        ← packSum_const,slot_packSum _ _ _ (fun _ _ => hr) i hi]
    · have h15 : i = 15 := by omega
      subst i
      rw [Nat.testBit_lt_two_pow hr]
      apply Nat.testBit_lt_two_pow
      rw [ones_eq _ _ (by decide),← packSum_const]
      exact packSum_lt _ _ _ fun _ _ => hr
  rw [←e]
  generalize slot 16 (r * ones 15 16) i = v
  rw [show v &&& 1 = v%2 from Nat.and_two_pow_sub_one_eq_mod v 1,Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero,Nat.div_one,one,decide_eq_true_eq]
  split <;> omega

def rows (r : ℕ) := Nat.mul 65535 (down r)
def cols (r : ℕ) := Nat.mul r (ones 16 16)

theorem row_wire (hr : r < 2^15) (hi : i < 16) {j : ℕ} (hj : j < 16) :
    (rows r).testBit (16*i+j) = r.testBit i := by
  have eq : slot 16 (rows r) i = 65535 * slot 16 (down r) i := by
    have bound (u : ℕ) (hu : u < 16) :
        65535 * slot 16 (down r) u + 0*slot 16 0 u + 0 < 2^16 := by
      rw [down_slot hr hu]
      cases r.testBit u <;> simp [one]
    change slot 16 (65535 * down r) i = _
    simpa only [zero_mul,add_zero] using slot_linear _ _ _ _ _ _ _ (by decide : 0 < 16) bound hi
  rw [← test_slot _ _ hj,eq,down_slot hr hi]
  cases r.testBit i
  · simp [one]
  · change (2^16-1 : ℕ).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]

theorem col_wire (hr : r < 2^15) (hi : i < 16) {j : ℕ} (hj : j < 16) :
    (cols r).testBit (16*i+j) = r.testBit j := by
  rw [← test_slot _ _ hj]
  change (slot 16 (r * ones 16 16) i).testBit j = _
  rw [(Lanes.const (show r < 65536 by omega) 16).read hi]

end N16.Graph.Tail
