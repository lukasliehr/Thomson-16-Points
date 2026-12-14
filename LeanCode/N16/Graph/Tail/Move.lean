module
public import N16.Graph.Tail.Card

/-!
# Moving a card to host coordinates

For each routing word, the two halves of the card undergo exactly
the same permutation. Matching the transported card is therefore
enough to conclude the original specification.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP

def Routes (f : ℕ → ℕ) :=
  ∃ σ : Equiv.Perm (Fin 16), ∀ z i j, bit (f z) i j = bit z (σ i) (σ j)

theorem Routes.init : Routes (fun z => z) := ⟨Equiv.refl _,fun _ _ _ => rfl⟩

theorem Routes.next {f : ℕ → ℕ} (h : Routes f) {d r : ℕ} (ok : good d r = true) (hd : 0 < d) :
    Routes (fun z => layer (f z) d r) := by
  obtain ⟨σ,g⟩ := h
  refine ⟨(switchPerm ok).trans σ,fun z i j => ?_⟩
  dsimp only
  rw [layer,hold_eq,switch_sound _ ok hd]
  exact g _ _ _

theorem routes (w : ℕ) : Routes (fun z => network z w) :=
  ((((((Routes.init.next (good1 w 0) (by decide)).next (good2 w 1) (by decide)).next
    (good4 w 2) (by decide)).next (good8 w 3) (by decide)).next (good4 w 4) (by decide)).next
    (good2 w 5) (by decide)).next (good1 w 6) (by decide)

theorem bit_test (a : ℕ) (i j : Fin 16) :
    bit a i j = a.testBit (16*i.val+j.val) := by
  rw [bit,tbit_eq_testBit,test_slot _ _ j.isLt]

theorem must_small (c : ℕ) : must c < 2^256 := by
  change c &&& mask 256 < _
  rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem checked_bits {A : Adj} {catalogue : List ℕ} {c : ℕ} (safe : Safe A catalogue c)
    (p : Equiv.Perm (Fin 16))
    (ok : ∀ i j, (A (p i) (p j) && bit (care c) i j) = bit (must c) i j) :
    InCatalogue A catalogue := by
  let row (i : ℕ) := nbCode (fun j => A (p (Fin.ofNat 16 i)) (p (Fin.ofNat 16 j)) = true) 16
  let z := packSum 16 16 row
  have sm (i : ℕ) (_ : i < 16) : row i < 2^16 := nbCode_lt _ _
  have small : z < 2^256 := packSum_lt _ _ _ sm
  have rep (i j : Fin 16) : bit z i j = A (p i) (p j) := by
    rw [bit,show slot 16 z i.val = row i from slot_packSum _ _ _ sm i i.isLt]
    apply Bool.eq_iff_iff.mpr
    simp only [row,nbCode_bit _ _ _ j.isLt,Fin.ofNat_val_eq_self]
  apply safe z p rep
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro l
  change (z &&& care c).testBit l = _
  rw [Nat.testBit_and]
  by_cases hl : l < 256
  · let i : Fin 16 := ⟨l/16,by omega⟩
    let j : Fin 16 := ⟨l%16,by omega⟩
    rw [show l = 16*i.val+j.val from (Nat.div_add_mod _ _).symm,←bit_test,←bit_test,←bit_test,rep]
    exact ok _ _
  · rw [Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hl))),
      Nat.testBit_lt_two_pow ((must_small c).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hl))),
      Bool.false_and]

def moved (c w : ℕ) :=
  Nat.lor (Nat.land (network (must c) w) (mask 256))
    (Nat.shiftLeft (network (care c) w) 256)

theorem move_must (c w : ℕ) (i j : Fin 16) :
    bit (must (moved c w)) i j = bit (network (must c) w) i j := by
  rw [bit_test,bit_test]
  change ((((network (must c) w &&& mask 256) ||| (network (care c) w <<< 256)) &&& mask 256)).testBit _ = _
  simp only [mask_eq,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
    show 16*i.val+j.val < 256 by omega,show ¬16*i.val+j.val ≥ 256 by omega,decide_true,decide_false,Bool.and_true,Bool.false_and,Bool.or_false]

theorem move_care (c w : ℕ) : care (moved c w) = network (care c) w := by
  change ((network (must c) w &&& mask 256) ||| (network (care c) w <<< 256)) >>> 256 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.or_div_two_pow,
    Nat.div_eq_of_lt (show network (must c) w &&& mask 256 < 2 ^ 256 from must_small _),
    Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.zero_or]

theorem move_safe {A : Adj} {catalogue : List ℕ} {c : ℕ} (safe : Safe A catalogue c) (w : ℕ) :
    Safe A catalogue (moved c w) := by
  intro x p hx he
  obtain ⟨σ,g⟩ := routes w
  apply checked_bits safe (σ.symm.trans p)
  intro i j
  have h := congrArg (fun y => bit y (σ.symm i) (σ.symm j))
    (show x &&& care (moved c w) = must (moved c w) from Nat.eq_of_beq_eq_true he)
  have hand (a b : ℕ) (u v : Fin 16) :
      bit (a &&& b) u v = (bit a u v && bit b u v) := by
    simp only [bit_test,Nat.testBit_and]
  rw [hand,hx,move_must,move_care] at h
  simp only [g,Equiv.apply_symm_apply] at h
  exact h

#print axioms move_safe
end N16.Graph.Tail
