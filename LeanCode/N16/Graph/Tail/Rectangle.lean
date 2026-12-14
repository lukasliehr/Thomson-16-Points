module
public import N16.Graph.Tail.Columns

/-!
# One moved obstruction covers a rectangle of projection pairs

For each new vertex, a card restricts one row and one column. The
restrictions leave all other bits free in every lane.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def mismatch (m x mask value : ℕ) :=
  Nat.xor (Nat.land x (scale m mask)) (scale m value)

def row14 (z i : ℕ) := clean (slot 16 z i)

def mismatches (m x c d : ℕ) :=
  Nat.lor
    (mismatch m x (row14 (care c) d) (row14 (must c) d))
    (mismatch m x (column (care c) d) (column (must c) d))

def faults (m x y c : ℕ) :=
  Nat.lor (mismatches m x c 14) (mismatches m y c 15)

def compatible (m x y c : ℕ) :=
  Nat.xor (ones 16 m) (gate m (faults m x y c) 1)

variable {m x y c d k r t i : ℕ}

theorem mismatch_read (hk : k < m) (hr : r < 2^14) (ht : t < 2^14) :
    slot 16 (mismatch m x r t) k = ((slot 16 x k &&& r) ^^^ t) := by
  change slot 16 ((x &&& scale m r) ^^^ scale m t) k = _
  rw [slot_xor,slot_and,read_scale (by omega : r < 65536) hk,
    read_scale (by omega : t < 65536) hk]

theorem row14_bit (z : ℕ) (u i : Fin 16) (hi : i.val < 14) :
    (row14 z u.val).testBit i = bit z u i := by
  rw [row14,clean_bit,decide_eq_true hi,Bool.true_and]
  rfl

theorem mismatch_small (hk : k < m) (hr : r < 2^14) (ht : t < 2^14) :
    slot 16 (mismatch m x r t) k < 2^14 := by
  rw [mismatch_read hk hr ht]
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_and,
    Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

theorem or_bound (hr : r < 2^14) (ht : t < 2^14) : r ||| t < 2^14 := by
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

theorem fault_bound (m x y c : ℕ) :
    Lanes m (faults m x y c) 16383 (slot 16 (faults m x y c)) := by
  intro k hk
  refine ⟨rfl,?_⟩
  apply Nat.le_of_lt_succ
  change slot 16 (mismatches m x c 14 ||| mismatches m y c 15) k < 2^14
  rw [slot_or]
  have case1 (x d : ℕ) : slot 16 (mismatches m x c d) k < 2^14 := by
    change slot 16 (mismatch m x (row14 (care c) d) (row14 (must c) d) |||
      mismatch m x (column (care c) d) (column (must c) d)) k < _
    rw [slot_or]
    exact or_bound (mismatch_small hk (clean_small _) (clean_small _))
      (mismatch_small hk (column_lt _ _) (column_lt _ _))
  exact or_bound (case1 x 14) (case1 y 15)

theorem no_fault (hk : k < m) (h : (slot 16 (compatible m x y c) k).testBit 0 = true) :
    slot 16 (mismatches m x c 14) k = 0 ∧ slot 16 (mismatches m y c 15) k = 0 := by
  change (slot 16 (ones 16 m ^^^ gate m (faults m x y c) 1) k).testBit 0 = true at h
  rw [slot_xor,read_one hk,gate_at (fault_bound _ _ _ _) (by decide) (by decide) hk] at h
  have he : slot 16 (faults m x y c) k = 0 := by
    split at h
    · exact (absurd h (by decide))
    · omega
  change slot 16 (mismatches m x c 14 ||| mismatches m y c 15) k = 0 at he
  rw [slot_or] at he
  exact ⟨Nat.eq_zero_of_le_zero ((Nat.left_le_or).trans he.le),
    Nat.eq_zero_of_le_zero ((Nat.right_le_or).trans he.le)⟩

theorem clean_match (hk : k < m) (u : Fin 16) (h : slot 16 (mismatches m x c u) k = 0)
    (j : Fin 16) (hj : j.val < 14) :
    (tbit (slot 16 x k) j && bit (care c) u j) = bit (must c) u j ∧
    (tbit (slot 16 x k) j && bit (care c) j u) = bit (must c) j u := by
  change slot 16 (mismatch m x (row14 (care c) u) (row14 (must c) u) |||
    mismatch m x (column (care c) u) (column (must c) u)) k = 0 at h
  rw [slot_or,mismatch_read hk (show row14 (care c) u < 2^14 from clean_small _) (show row14 (must c) u < 2^14 from clean_small _),
    mismatch_read hk (column_lt _ _) (column_lt _ _)] at h
  have e := congrArg (fun z : ℕ => z.testBit j) h
  have bx : ∀ a b : Bool, (a ^^ b) = false ↔ a=b := by decide
  simp only [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.zero_testBit,
    row14_bit _ _ _ hj,column_bit _ _ _ hj,Bool.or_eq_false_iff,
    bx] at e
  simpa only [tbit_eq_testBit] using e

end N16.Graph.Tail
