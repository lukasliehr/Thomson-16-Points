module
public import N16.Graph.Fan.Split
public import N16.Graph.Tail.Stats
public import N16.Graph.Tail.Lanes

/-!
# Updating sixteen adjacency rows by one multiplication

When the current patch has fewer than fifteen vertices, multiplication
by a repeated 15-bit unit vector places the i-th bit of the new row at
position 16i. A mask retains exactly these bits, and a shift writes them
to the new column.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset
open N16.Separation.Net (slot_and slot_or)
open N16.Graph.Tail (test_slot)
set_option maxHeartbeats 1500000

def deposit (s : ℕ) := Nat.land (Nat.mul s (ones 15 16)) (ones 16 16)

def insert (n R s : ℕ) :=
  Nat.lor R (Nat.lor (Nat.shiftLeft (deposit s) n) (Nat.shiftLeft s (Nat.mul 16 n)))

def rectangle (n R : ℕ) :=
  ∀ i j : ℕ, i < 16 → j < 16 → tbit (slot 16 R i) j = true → i < n ∧ j < n

def Matrix (P : Patch) (R : ℕ) : Prop :=
  ∀ i j, i < P.n → j < P.n → tbit (slot 16 R i) j = ((i != j) && adjG P.edges i j)

theorem deposited (s i : ℕ) (hs : s < 2^15) (hi : i < 15) :
    slot 16 (deposit s) i = (tbit s i).toNat := by
  change slot 16 ((s * ones 15 16) &&& ones 16 16) i = _
  rw [slot_and,Tail.read_one (by omega : i < 16)]
  have he : slot 15 (s * ones 15 16) i = s := by
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact slot_packSum _ _ _ (fun _ _ => hs) i (by omega)
  have e : (slot 16 (s * ones 15 16) i).testBit 0 = tbit s i := by
    rw [test_slot _ _ (by decide : 0 < 16),tbit_eq_testBit,
      show 16*i+0 = 15*i+i by omega,←test_slot _ _ hi,he]
  rw [←e]
  generalize slot 16 (s * ones 15 16) i = v
  have hm : v &&& 1 = v%2 := Nat.and_two_pow_sub_one_eq_mod v 1
  rw [hm,Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt v (by decide : 0<2)
  simp only [pow_zero,Nat.div_one]
  interval_cases c : v%2 <;> decide

theorem deposit_bit (s i j : ℕ) (hs : s < 2^15) (hi : i < 15) (hj : j < 16) :
    (deposit s).testBit (16*i+j) = (decide (j=0) && tbit s i) := by
  rw [←test_slot _ _ hj,deposited _ _ hs hi]
  cases tbit s i
  · simp
  · change ((2:ℕ)^0).testBit j = _
    rw [Nat.testBit_two_pow]
    simp [eq_comm]

theorem column_bit (s i j n : ℕ) (hs : s < 2^15) (hi : i < 15) (hj : j < 16) (hn : n < 15) :
    (deposit s <<< n).testBit (16*i+j) = (decide (j=n) && tbit s i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases le : n ≤ j
  · rw [decide_eq_true (by omega : 16*i+j ≥ n),Bool.true_and,show 16*i+j-n=16*i+(j-n) by omega,
      deposit_bit _ _ _ hs hi (by omega)]
    by_cases h : j=n
    · simp [h]
    · simp [h,show j-n ≠ 0 by omega]
  · have ne : j ≠ n := by omega
    rw [decide_eq_false ne,Bool.false_and]
    by_cases h : i=0
    · simp [h,le]
    rw [show 16*i+j-n=16*(i-1)+(16+j-n) by omega,deposit_bit _ _ _ hs (by omega) (by omega),
      decide_eq_false (by omega : 16+j-n ≠ 0)]
    simp

theorem row_bit (s i j n : ℕ) (hs : s < 2^15) (hj : j < 16) :
    (s <<< (16*n)).testBit (16*i+j) = (decide (i=n) && tbit s j) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i n with lt | rfl | gt
  · rw [decide_eq_false (by omega : ¬16*i+j ≥ 16*n),decide_eq_false lt.ne,Bool.false_and,Bool.false_and]
  · rw [decide_eq_true (by omega : 16*i+j ≥ 16*i),decide_eq_true rfl,
      Nat.add_sub_cancel_left,tbit_eq_testBit]
  · rw [decide_eq_false gt.ne',Nat.testBit_lt_two_pow
      (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 15 ≤ 16*i+j-16*n)))]
    simp

theorem insert_bit (R s i j n : ℕ) (hs : s < 2^15)
    (hi : i < 15) (hj : j < 16) (hn : n < 15) :
    tbit (slot 16 (insert n R s) i) j =
      (tbit (slot 16 R i) j || ((decide (j=n) && tbit s i) || (decide (i=n) && tbit s j))) := by
  rw [tbit_eq_testBit,test_slot _ _ hj]
  change ((R ||| ((deposit s <<< n) ||| (s <<< (16*n)))).testBit (16*i+j)) = _
  rw [Nat.testBit_or,Nat.testBit_or,column_bit _ _ _ _ hs hi hj hn,row_bit _ _ _ _ hs hj,
    ←test_slot _ _ hj,←tbit_eq_testBit]

def Clean (n R : ℕ) :=
  ∀ i j : ℕ, i < 15 → j < 15 → tbit (slot 16 R i) j = true → i < n ∧ j < n

variable {P : Patch} {s R : ℕ}

theorem Clean.add {n : ℕ} (h : Clean n R) (hn : n < 15) (hs : s < 2^n) :
    Clean (n+1) (insert n R s) := by
  intro i j hi hj he
  rw [insert_bit _ _ _ _ _ (hs.trans_le (Nat.pow_le_pow_right (by decide) hn.le)) hi (by omega) hn] at he
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at he
  have sl {u : ℕ} (ha : tbit s u = true) : u<n := by
    by_contra! hge
    rw [tbit_eq_testBit,Nat.testBit_lt_two_pow (hs.trans_le
      (Nat.pow_le_pow_right (by decide) hge))] at ha
    contradiction
  rcases he with a|⟨a,b⟩|⟨a,b⟩
  · have := h i j hi hj a
    omega
  · have := sl b
    omega
  · have := sl b
    omega

theorem add_high (he : P.edges < 2^pairs P.n) {i : ℕ} (lt : i < P.n) :
    adjG (P.add s).edges i P.n = tbit s i := by
  change adjG (P.edges + (s <<< pairs P.n)) i P.n = _
  rw [Nat.shiftLeft_eq,adjG_lt lt,tbit_ext_hi he]

theorem add_old (he : P.edges < 2^pairs P.n) {i j : ℕ} (ne : i ≠ j)
    (hi : i < P.n) (hj : j < P.n) :
    adjG (P.add s).edges i j = adjG P.edges i j := by
  change adjG (P.edges + (s <<< pairs P.n)) i j = _
  rw [Nat.shiftLeft_eq]
  rcases lt_or_gt_of_ne ne with a | a
  · rw [adjG_lt a,adjG_lt a,tbit_ext_lo he (pairs_add_lt a hj)]
  · rw [adjG_symm _ ne,adjG_symm P.edges ne,adjG_lt a,adjG_lt a,
      tbit_ext_lo he (pairs_add_lt a hi)]

theorem Matrix.add (h : Matrix P R) (hr : Clean P.n R) (hn : P.n < 15)
    (he : P.edges < 2^pairs P.n) (hs : s < 2^P.n) :
    Matrix (P.add s) (insert P.n R s) := by
  intro i j hi hj
  change i < P.n+1 at hi
  change j < P.n+1 at hj
  have h0 (a b : ℕ) (ha : a < 15) (hb : b < 15) (e : a=P.n ∨ b=P.n) :
      tbit (slot 16 R a) b = false := by
    rw [Bool.eq_false_iff]
    intro h'
    have := hr a b ha hb h'
    omega
  have hi' : i<15 := by omega
  have hj' : j<15 := by omega
  rw [insert_bit _ _ _ _ _ (hs.trans_le (Nat.pow_le_pow_right (by decide) hn.le)) hi' (by omega) hn]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with b|rfl
  · rw [h i j a b]
    by_cases ne : i=j
    · simp [ne,a.ne,b.ne]
    · simp [a.ne,b.ne,add_old he ne a b]
  · simp [h0 i P.n hi' hj' (.inr rfl),a.ne,add_high he a]
  · rw [adjG_symm _ b.ne']
    simp [h0 P.n j hi' hj' (.inl rfl),b.ne,b.ne',add_high he b]
  · rw [h0 _ _ hi' hj' (.inl rfl),tbit_eq_testBit s,Nat.testBit_lt_two_pow hs]
    simp

end N16.Graph.Fan
