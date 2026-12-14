module
public import N16.Graph.Tail.Numeric

/-! # Parallel checks on the degrees of the fourteen old labels -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset Sectors

variable {P : Patch} {a b R M T : ℕ} {e : Bool} {A : Adj}
variable {p : Equiv.Perm (Fin 16)} {stars bad : List Patch}

theorem old_degree (hp : P.n = 14) (hs : Stats P R M T) (s : Simple (full P a b e))
    {i : ℕ} (hi : i < 14) :
    deg (full P a b e) (Fin.ofNat 16 i) =
      bits (slot 16 R i) + one (tbit a i) + one (tbit b i) := by
  rw [up_degree s,sum_range_succ,sum_range_succ _ 14]
  change ((∑ j ∈ range 14, one (full P a b e (Fin.ofNat 16 j) (Fin.ofNat 16 i))) +
    one (full P a b e 14 (Fin.ofNat 16 i)) + one (full P a b e 15 (Fin.ofNat 16 i))) = _
  rw [s.sym 14,s.sym 15,old_a hi,old_b hi]
  rw [Nat.add_right_cancel_iff,Nat.add_right_cancel_iff]
  unfold bits
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [s.sym,hs.1 i j (hp.symm ▸ hi) (hp.symm ▸ hj')]
  by_cases ne : i = j
  · subst j
    rw [s.diag]
    simp
  have hne : Fin.ofNat 16 i ≠ Fin.ofNat 16 j := by
    intro he
    have := congrArg Fin.val he
    change i%16 = j%16 at this
    omega
  unfold full
  rw [if_neg hne,show (Fin.ofNat 16 i).val = i from Nat.mod_eq_of_lt (by omega),
    show (Fin.ofNat 16 j).val = j from Nat.mod_eq_of_lt (by omega),if_pos hi,if_pos hj']
  rw [bne_iff_ne.mpr ne,Bool.true_and]

/-- Gather the low bits of the first n slots. -/
def gather (r : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Nat.lor z (Nat.shiftLeft (Nat.land 1 (Nat.shiftRight r (Nat.mul 16 i))) i))

theorem gather_bit (r n i : ℕ) :
    (gather r n).testBit i = (decide (i < n) && (slot 16 r i).testBit 0) := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    change (gather r n ||| ((1 &&& (r >>> (16*n))) <<< n)).testBit i = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,ih]
    rcases lt_trichotomy i n with h|h|h
    · simp [h,h.not_ge,Nat.lt_succ_of_lt h]
    · subst i
      rw [test_slot _ _ (by decide : 0 < 16)]
      simp
    · have h' : 1 < 2^(i-n) := Nat.one_lt_two_pow (by omega)
      simp [h.not_gt,show ¬i<n+1 by omega,Nat.testBit_lt_two_pow h']

theorem gather_small (r : ℕ) : gather r 14 < 2^14 := by
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,gather_bit]
  simp

def oldLow (R : ℕ) :=
  gather (Nat.xor (ones 16 14) (gate 14 (parallelBits 14 R) 4)) 14

def oldHigh (R : ℕ) :=
  gather (gate 14 (parallelBits 14 R) 5) 14

theorem oldLow_at (R i : ℕ) : (oldLow R).testBit i =
    decide (i < 14 ∧ bits (slot 16 R i) < 4) := by
  unfold oldLow
  rw [gather_bit]
  by_cases h : i < 14
  · change (decide (i < 14) && (slot 16 (ones 16 14 ^^^ gate 14 (parallelBits 14 R) 4) i).testBit 0) = _
    rw [slot_xor,read_one h,gate_at (parallel_bits _ _) (by decide) (by decide) h]
    split <;> simp_all
  · simp [h]

theorem oldHigh_at (R i : ℕ) : (oldHigh R).testBit i =
    decide (i < 14 ∧ 5 ≤ bits (slot 16 R i)) := by
  unfold oldHigh
  rw [gather_bit]
  by_cases h : i < 14
  · rw [gate_at (parallel_bits _ _) (by decide) (by decide) h]
    split <;> simp_all
  · simp [h]

def miss (lo hi x y : ℕ) :=
  Nat.lor (Nat.xor lo (Nat.land lo (Nat.lor x y))) (Nat.land hi (Nat.land x y))

theorem miss_eq {x y : ℕ} (h : ∀ i < 14,
    4 ≤ bits (slot 16 R i) + one (tbit x i) + one (tbit y i) ∧
    bits (slot 16 R i) + one (tbit x i) + one (tbit y i) ≤ 6) :
    miss (oldLow R) (oldHigh R) x y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((oldLow R ^^^ (oldLow R &&& (x ||| y))) ||| (oldHigh R &&& (x &&& y)))).testBit i = _
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,oldLow_at,oldHigh_at,Nat.zero_testBit]
  by_cases hi : i < 14
  · have hb := h i hi
    simp only [one,tbit_eq_testBit] at hb
    cases ex : x.testBit i <;> cases ey : y.testBit i <;>
      simp [ex,ey,hi] at hb ⊢ <;> omega
  · simp [hi]

def scale (m a : ℕ) := Nat.mul a (ones 16 m)

theorem read_scale {m i x : ℕ} (h : x < 65536) (hi : i < m) :
    slot 16 (scale m x) i = x := (Lanes.const h m).read hi

def absent (m R x y : ℕ) :=
  miss (scale m (oldLow R)) (scale m (oldHigh R)) x y

theorem read_absent {m i : ℕ} (R x y : ℕ) (hi : i < m) :
    slot 16 (absent m R x y) i = miss (oldLow R) (oldHigh R) (slot 16 x i) (slot 16 y i) := by
  have lo : oldLow R < 65536 := (gather_small _).trans (by decide)
  have he : oldHigh R < 65536 := (gather_small _).trans (by decide)
  let u := scale m (oldLow R)
  let v := scale m (oldHigh R)
  change slot 16 ((u ^^^ (u &&& (x ||| y))) ||| (v &&& (x &&& y))) i = _
  rw [slot_or,slot_xor,slot_and,slot_or,slot_and,slot_and]
  unfold u v
  rw [read_scale lo hi,read_scale he hi]
  rfl

theorem absent_small (m R x y : ℕ) : Lanes m (absent m R x y) 16383
    (slot 16 (absent m R x y)) := by
  intro i hi
  refine ⟨rfl,?_⟩
  rw [read_absent _ _ _ hi]
  apply Nat.le_of_lt_succ
  change miss _ _ _ _ < 2^14
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro j
  change ((((oldLow R ^^^ (oldLow R &&& (_ ||| _))) ||| (oldHigh R &&& (_ &&& _)))) >>> 14).testBit j = _
  simp [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,oldLow_at,oldHigh_at]

def oldScreen (m R x y : ℕ) := within m (absent m R x y) 0 0

theorem old_screen_at {m j x y : ℕ} (hj : j < m) (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad)
    (h : ∀ i l, full P (slot 16 x j) (slot 16 y j) e i l = A (p i) (p l)) :
    slot 16 (oldScreen m R x y) j = 1 := by
  have s : Simple (full P (slot 16 x j) (slot 16 y j) e) :=
    ⟨fun i => (h i i).trans (ok.diag _),fun i l => (h i l).trans ((ok.comm _ _).trans (h l i).symm)⟩
  apply within_at (absent_small _ _ _ _) (by decide) (by decide) hj (Nat.zero_le _)
  rw [read_absent _ _ _ hj]
  apply Nat.le_of_eq
  apply miss_eq
  intro i hi
  rw [← old_degree hp hs s hi,deg_under h]
  exact ok.degrees _

#print axioms old_screen_at
end N16.Graph.Tail
