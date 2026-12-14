module
public import N16.Graph.Tail.Rectangle
public import N16.Graph.Tail.Check

/-! # Acceptance of both remaining orientations by a single masked card -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

/-- All entries except the two off-diagonal rectangles. -/
def fixedMask : ℕ := 0xc000c0003fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff

def fixed (R c : ℕ) (e : Bool) :=
  Nat.beq (Nat.land fixedMask (Nat.land (board R 0 0 e) (care c)))
    (Nat.land fixedMask (must c))

variable {m x y c d k r t i n masks R M T : ℕ} {e : Bool}
variable {P : Patch} {A : Adj} {catalogue : List ℕ} {p : Equiv.Perm (Fin 16)}

theorem fixed_match (hp : P.n = 14) (hs : Stats P R M T) (h : fixed R c e = true)
    (a b : ℕ) (i j : Fin 16) (hi : i.val < 14 ↔ j.val < 14) :
    (full P a b e i j && bit (care c) i j) = bit (must c) i j := by
  have maskOk : ∀ i j : Fin 16, (i.val < 14 ↔ j.val < 14) → bit fixedMask i j = true :=
    by decide +kernel
  have eq : fixedMask &&& (board R 0 0 e &&& care c) = fixedMask &&& must c :=
    Nat.eq_of_beq_eq_true h
  have he := congrArg (fun z => bit z i j) eq
  have ab (u v : ℕ) : bit (u &&& v) i j = (bit u i j && bit v i j) := by
    simp only [bit_test,Nat.testBit_and]
  rw [ab,ab,ab,maskOk i j hi,Bool.true_and,Bool.true_and,board_read hp hs] at he
  refine Eq.trans ?_ he
  by_cases a : i.val < 14
  · simp only [full,a,hi.mp a,if_true]
  · have b := mt hi.mpr a
    simp only [full,a,b,if_false]

theorem use_moved (hp : P.n = 14) (hs : Stats P R M T)
    (valid : Safe A catalogue c) (hk : k < m)
    (h : ∀ i j, full P (slot 16 x k) (slot 16 y k) e i j = A (p i) (p j))
    (hf : fixed R c e = true) (hv : (slot 16 (compatible m x y c) k).testBit 0 = true) :
    InCatalogue A catalogue := by
  obtain ⟨hl,hr⟩ := no_fault hk hv
  apply checked_bits valid p
  intro i j
  rw [← h]
  by_cases a : i.val < 14
  · by_cases b : j.val < 14
    · exact fixed_match hp hs hf _ _ _ _ (by simp [a,b])
    rcases (show j = 14 ∨ j = 15 by omega) with rfl|rfl
    · rw [full,if_neg (show i ≠ 14 by omega),if_pos a]
      exact (clean_match hk 14 hl i a).2
    · rw [full,if_neg (show i ≠ 15 by omega),if_pos a]
      exact (clean_match hk 15 hr i a).2
  · by_cases b : j.val < 14
    · rcases (show i = 14 ∨ i = 15 by omega) with rfl|rfl
      · rw [full,if_neg (show (14 : Fin 16) ≠ j by omega),if_neg a,if_pos b]
        exact (clean_match hk 14 hl j b).1
      · rw [full,if_neg (show (15 : Fin 16) ≠ j by omega),if_neg a,if_pos b]
        exact (clean_match hk 15 hr j b).1
    exact fixed_match hp hs hf _ _ _ _ (by simp [a,b])

def credit (m x y R c : ℕ) :=
  let v := compatible m x y c
  Nat.lor (cond (fixed R c false) v 0)
    (cond (fixed R c true) (Nat.shiftLeft v 1) 0)

theorem compatible_bit {j : ℕ} (hj : j < 16) (ne : j ≠ 0) :
    (compatible m x y c).testBit (16*k+j) = false := by
  have high (w : ℕ) : ((w >>> 15) &&& ones 16 m).testBit (16*k+j) = false := by
    rw [← test_slot _ _ hj,slot_and]
    by_cases h : k < m
    · rw [read_one h,Nat.testBit_and,Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ne),Bool.and_false]
    · have low : ones 16 m < 2 ^ (16*k) := by
        rw [ones_eq _ _ (by decide)]
        exact (packSum_lt 16 m (fun _ => 1) (fun _ _ => by decide)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [slot_eq 16 (ones 16 m),Nat.div_eq_of_lt low]
      simp
  change (ones 16 m ^^^ (( _ >>> 15) &&& ones 16 m)).testBit (16*k+j) = _
  rw [Nat.testBit_xor,high]
  have z := high (ones 16 m <<< 15)
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.and_self] at z
  simp [z]

theorem credit_hit (h : (credit m x y R c).testBit (code k e) = true) :
    fixed R c e = true ∧ (slot 16 (compatible m x y c) k).testBit 0 = true := by
  let v := compatible m x y c
  change ((bif fixed R c false then v else 0) ||| (bif fixed R c true then v <<< 1 else 0)).testBit _ = true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  cases e with
  | false =>
    change Nat.testBit _ (16*k+0) = true ∨ Nat.testBit _ (16*k+0) = true at h
    rcases h with h|h
    · cases h₀ : fixed R c false
      · simp [h₀] at h
      · rw [h₀,cond_true,←test_slot _ _ (by decide : 0 < 16)] at h
        exact ⟨rfl,h⟩
    · cases h₀ : fixed R c true
      · simp [h₀] at h
      · rw [h₀,cond_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h
        rw [show 16*k+0-1 = 16*(k-1)+15 by omega] at h
        exact (Bool.false_ne_true ((compatible_bit (k := k-1) (by decide : 15 < 16)
          (by decide)).symm.trans h.2)).elim
  | true =>
    change Nat.testBit _ (16*k+1) = true ∨ Nat.testBit _ (16*k+1) = true at h
    rcases h with h|h
    · cases h₀ : fixed R c false
      · simp [h₀] at h
      · rw [h₀,cond_true] at h
        exact (Bool.false_ne_true ((compatible_bit (k := k) (by decide : 1 < 16)
          (by decide)).symm.trans h)).elim
    · cases h₀ : fixed R c true
      · simp [h₀] at h
      · rw [h₀,cond_true,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.add_sub_cancel] at h
        rw [test_slot _ _ (by decide : 0 < 16),add_zero]
        exact ⟨rfl,h.2⟩

#print axioms use_moved
end N16.Graph.Tail
