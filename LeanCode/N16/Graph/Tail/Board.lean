module
public import N16.Graph.Tail.Network
public import N16.Graph.Tail.Degrees

/-! # The 256-bit adjacency matrix of a completion -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def clean (x : ℕ) := Nat.land x 16383

theorem clean_small (x : ℕ) : clean x < 2^14 := by
  change x &&& (2^14-1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem clean_bit (x i : ℕ) : (clean x).testBit i = (decide (i < 14) && tbit x i) := by
  change (x &&& (2^14-1)).testBit _ = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,tbit_eq_testBit,Bool.and_comm]

def col (a d : ℕ) := Nat.shiftLeft (down (clean a)) d

theorem readCol (a : ℕ) {d i j : ℕ} (hd : d < 16) (hi : i < 16) (hj : j < 16) :
    (col a d).testBit (16*i+j) =
      (decide (j=d) && (decide (i < 14) && tbit a i)) := by
  have ha : clean a < 2^15 := (clean_small a).trans (by decide)
  have h (u : ℕ) (hu : u < 16) :
      2^d * slot 16 (down (clean a)) u + 0*slot 16 0 u + 0 < 2^16 := by
    rw [down_slot ha hu]
    cases (clean a).testBit u <;> simp [one]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  rw [←test_slot _ _ hj]
  change (slot 16 (down (clean a) <<< d) i).testBit j = _
  rw [Nat.shiftLeft_eq,mul_comm]
  have eq := slot_linear _ _ _ _ _ _ _ (by decide : 0 < 16) h hi
  simp only [zero_mul,add_zero] at eq
  rw [eq,down_slot ha hi,clean_bit]
  cases decide (i < 14) && tbit a i <;> simp [one,Nat.testBit_two_pow,eq_comm]

def put (a d : ℕ) := Nat.shiftLeft (clean a) (Nat.mul 16 d)

theorem readPut (a d i : ℕ) {j : ℕ} (hj : j < 16) :
    (put a d).testBit (16*i+j) = (decide (i=d) && (decide (j < 14) && tbit a j)) := by
  change (clean a <<< (16*d)).testBit _ = _
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i d with h|h|h
  · rw [decide_eq_false h.ne,decide_eq_false (by omega : ¬ 16*i+j ≥ 16*d),Bool.false_and,Bool.false_and]
  · subst d
    rw [decide_eq_true rfl,decide_eq_true (by omega : 16*i+j ≥ 16*i),
      Nat.add_sub_cancel_left,clean_bit]
  · rw [decide_eq_false h.ne',Nat.testBit_lt_two_pow
      ((clean_small a).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ 16*i+j-16*d)))]
    simp

def join (a d : ℕ) := Nat.lor (put a d) (col a d)

def core (R : ℕ) := Nat.land R (Nat.mul 16383 (ones 16 14))

def pairEdge (e : Bool) := cond e (Nat.lor (Nat.shiftLeft 1 239) (Nat.shiftLeft 1 254)) 0

def board (R a b : ℕ) (e : Bool) :=
  Nat.lor (core R) (Nat.lor (join a 14) (Nat.lor (join b 15) (pairEdge e)))

theorem read_core (R : ℕ) {i j : ℕ} (hj : j < 16) :
    (core R).testBit (16*i+j) =
      (decide (i < 14) && decide (j < 14) && tbit (slot 16 R i) j) := by
  change (R &&& (16383 * ones 16 14)).testBit _ = _
  rw [← test_slot _ _ hj,slot_and,Nat.testBit_and,tbit_eq_testBit]
  by_cases hi : i < 14
  · rw [(Lanes.const (by decide : 16383 < 65536) 14).read hi,
      show 16383=(2:ℕ)^14-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
      Bool.true_and,Bool.and_comm]
  · have ee : 16383 * ones 16 14 < 2^(16*i+j) := by
      rw [ones_eq _ _ (by decide),←packSum_const]
      exact (packSum_lt 16 14 (fun _ => 16383) (fun _ _ => by decide)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [test_slot (16383 * ones 16 14) i hj,Nat.testBit_lt_two_pow ee,decide_eq_false hi]
    simp

theorem read_pairEdge (e : Bool) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    (pairEdge e).testBit (16*i+j) =
      (e && ((decide (i=14) && decide (j=15)) || (decide (i=15) && decide (j=14)))) := by
  cases e with
  | false => simp [pairEdge]
  | true =>
    change ((1 <<< 239 ||| 1 <<< 254 : ℕ)).testBit _ = _
    rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff]
    omega

variable {P : Patch} {a b R M T : ℕ} {e : Bool}

theorem board_read (hp : P.n = 14) (hs : Stats P R M T) (i j : Fin 16) :
    bit (board R a b e) i j = full P a b e i j := by
  rw [bit,tbit_eq_testBit,test_slot _ _ j.isLt]
  change (core R ||| ((put a 14 ||| col a 14) |||
    ((put b 15 ||| col b 15) ||| pairEdge e))).testBit _ = _
  simp only [Nat.testBit_or,read_core _ j.isLt,readCol _ (by decide : 14 < 16) i.isLt j.isLt,
    readCol _ (by decide : 15 < 16) i.isLt j.isLt,readPut _ _ _ j.isLt,read_pairEdge _ i.isLt j.isLt]
  rcases (show i.val < 14 ∨ i = 14 ∨ i = 15 by omega) with hi|rfl|rfl <;>
    rcases (show j.val < 14 ∨ j = 14 ∨ j = 15 by omega) with hj|rfl|rfl
  · rw [hs.1 i j (hp.symm ▸ hi) (hp.symm ▸ hj)]
    by_cases h : i = j
    · simp [h,full,show j.val ≠ 14 by omega,show j.val ≠ 15 by omega]
    · rw [bne_iff_ne.mpr (show i.val ≠ j.val by omega)]
      simp [hi,hj,full,h,show i.val ≠ 14 by omega,show i.val ≠ 15 by omega,
        show j.val ≠ 14 by omega,show j.val ≠ 15 by omega]
  · simp [hi,full,show i.val ≠ 14 by omega,show i.val ≠ 15 by omega,show i ≠ 14 by omega]
  · simp [hi,full,show i.val ≠ 14 by omega,show i.val ≠ 15 by omega,show i ≠ 15 by omega]
  · simp [hj,full,show j.val ≠ 14 by omega,show j.val ≠ 15 by omega,show (14 : Fin 16) ≠ j by omega]
  · simp [full]
  · simp [full]
  · simp [hj,full,show j.val ≠ 14 by omega,show j.val ≠ 15 by omega,show (15 : Fin 16) ≠ j by omega]
  · simp [full]
  · simp [full]

#print axioms board_read
end N16.Graph.Tail

