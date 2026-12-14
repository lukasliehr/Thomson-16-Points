module
public import N16.Graph.Tail.Move

/-!
# Extract a fourteen-bit column by a single multiplication

Multiplication by the periodic word moves the desired bits to a
contiguous field. The short inverse test covers all possible columns,
independently of the surrounding graph.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Cover N16.Separation.Net

def compress (z : ℕ) :=
  clean (Nat.shiftRight (Nat.mul (Nat.land z (ones 16 14)) (ones 15 14)) 195)

noncomputable def testColumn (b : ℕ) :=
  every (fun i => strict (Nat.add (Nat.mul b 128) i) fun x =>
    Nat.beq (compress (down x)) x) 128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem column_ok : every testColumn 128 = true := by decide +kernel

theorem inverse {x : ℕ} (h : x < 2^14) : compress (down x) = x := by
  have hh := (every_iff _ _).mp column_ok (x/128) (by omega)
  rw [testColumn,every_iff] at hh
  have ht := hh (x%128) (by omega)
  rw [strict_eq,Nat.add_eq,Nat.mul_eq,mul_comm,Nat.div_add_mod] at ht
  exact Nat.eq_of_beq_eq_true ht

theorem first_bit {x y : ℕ} (h : x.testBit 0 = y.testBit 0) : x &&& 1 = y &&& 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases a : i = 0
  · rw [a,h]
  · have t : 1 < 2^i := Nat.one_lt_two_pow a
    rw [Nat.testBit_lt_two_pow t,Bool.and_false,Bool.and_false]

theorem compress_eq (z : ℕ) : compress z = gather z 14 := by
  have hs := gather_small (r := z)
  have he : z &&& ones 16 14 = down (gather z 14) &&& ones 16 14 := by
    have hl : ones 16 14 < 2^(16*14) := by
      rw [ones_eq _ _ (by decide)]
      exact packSum_lt _ _ _ (fun _ _ => by decide)
    apply packSum_slot 16 14 _ (lt_of_le_of_lt Nat.and_le_right hl) |>.symm.trans
    refine Eq.trans ?_ (packSum_slot 16 14 _ (lt_of_le_of_lt Nat.and_le_right hl))
    apply packSum_congr
    intro i hi
    rw [slot_and,slot_and,read_one hi,down_slot (hs.trans (by decide)) (by omega),
      gather_bit,decide_eq_true hi,Bool.true_and]
    apply first_bit
    cases (slot 16 z i).testBit 0 <;> rfl
  change clean (((z &&& ones 16 14) * ones 15 14) >>> 195) = _
  rw [he]
  exact inverse hs

def column (z i : ℕ) := compress (Nat.shiftRight z i)

theorem column_lt (z i : ℕ) : column z i < 2^14 := clean_small _

theorem column_bit (z : ℕ) (u i : Fin 16) (hi : i.val < 14) :
    (column z u.val).testBit i = bit z i u := by
  change (compress (z >>> u.val)).testBit _ = _
  rw [compress_eq,gather_bit,decide_eq_true hi,Bool.true_and,test_slot _ _ (by decide : 0 < 16),
    Nat.testBit_shiftRight,add_zero,add_comm,bit_test]

#print axioms column_bit
end N16.Graph.Tail

