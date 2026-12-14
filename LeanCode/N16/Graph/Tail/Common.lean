module
public import N16.Graph.Tail.Cuts

/-! # The common-neighbor and extreme-degree tests at the last edge -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset Sectors

variable {A : Adj} {stars bad : List Patch}

theorem distinctPair (ok : Eligible A stars bad) {i j : Fin 16} (h : A i j = true) : i ≠ j := by
  rintro rfl
  rw [ok.diag] at h
  exact Bool.false_ne_true h

set_option maxHeartbeats 800000 in
theorem forbidden4 (ok : Eligible A stars bad) {u v x y : Fin 16}
    (e : A u v = true) (f : A x y = true)
    (hux : A u x = true) (huy : A u y = true) (hvx : A v x = true) (hvy : A v y = true) : False := by
  let p : Fin 4 → Fin 16 := ![u,v,x,y]
  have z : ∀ i j : Fin 4, i ≠ j → A (p i) (p j) = true := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;> first | exact (h rfl).elim | assumption | (rw [ok.comm]; assumption)
  have hid : Function.Injective p := fun i j h => by
    by_contra hn
    exact distinctPair ok (z i j hn) h
  apply ok.special clique4 (by simp) u
  refine ⟨p,hid,fun i hi => congrArg p (show i = (0 : Fin 4) from Fin.ext hi),?_,?_⟩
  · intro i j hn
    rw [z i j hn]
    exact (by decide : ∀ i j : Fin 4, i ≠ j → adjG clique4.edges i j = true) i j hn
  · intro i hi
    exact False.elim ((by decide : ∀ i : Fin 4, tbit clique4.closed i ≠ true) i hi)

set_option maxHeartbeats 900000 in
theorem pages_le (ok : Eligible A stars bad) {u v : Fin 16} (e : A u v = true) :
    (adjacent A u ∩ adjacent A v).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  simp only [adjacent,mem_inter,mem_filter,mem_univ,true_and] at ha hb hc
  obtain ⟨h₁,h₂⟩ := ha
  obtain ⟨h₃,h₄⟩ := hb
  obtain ⟨h₅,h₆⟩ := hc
  have ab : A a b = false := Bool.eq_false_iff.mpr (fun f => forbidden4 ok e f h₁ h₃ h₂ h₄)
  have ac : A a c = false := Bool.eq_false_iff.mpr (fun f => forbidden4 ok e f h₁ h₅ h₂ h₆)
  have bc : A b c = false := Bool.eq_false_iff.mpr (fun f => forbidden4 ok e f h₃ h₅ h₄ h₆)
  let p : Fin 5 → Fin 16 := ![u,v,a,b,c]
  have ne : ∀ i j : Fin 5, i < j → p i ≠ p j := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact (absurd h (by decide)) | assumption | apply distinctPair ok; assumption
  have hid : Function.Injective p := by
    intro i j h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (ne _ _ hij h).elim
    · exact hij
    · exact (ne _ _ hij h.symm).elim
  have up : ∀ i j : Fin 5, i < j → A (p i) (p j) = adjG book.edges i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;> first | exact (absurd h (by decide)) | assumption
  apply ok.special book (by simp) u
  refine ⟨p,hid,fun i hi => congrArg p (show i = (0 : Fin 5) from Fin.ext hi),?_,?_⟩
  · intro i j hn
    rcases hn.lt_or_gt with h|h
    · exact (up i j h).symm
    · rw [ok.comm,adjG_symm _ (show i.val ≠ j.val from fun he => hn (Fin.ext he))]
      exact (up j i h).symm
  · intro i hi
    exact False.elim ((by decide : ∀ i : Fin 5, tbit book.closed i ≠ true) i hi)

variable {P : Patch} {a b R M T : ℕ} {e : Bool} {p : Equiv.Perm (Fin 16)}

theorem small_shared (ok : Eligible A stars bad)
    (h : ∀ i j, full P a b e i j = A (p i) (p j)) : shared a b e ≤ 2 := by
  cases e with
  | false => simp [shared]
  | true =>
    have hv : A (p 14) (p 15) = true := (h 14 15).symm
    let f (i : ℕ) := one (A (p (Fin.ofNat 16 i)) (p 14) && A (p (Fin.ofNat 16 i)) (p 15))
    have full16 : (∑ i ∈ range 16, f i) = (adjacent A (p 14) ∩ adjacent A (p 15)).card := by
      have es : adjacent A (p 14) ∩ adjacent A (p 15) =
          univ.filter (fun v => (A (p 14) v && A (p 15) v) = true) := by
        ext i
        simp [adjacent]
      rw [es,card_filter,← Fin.sum_univ_eq_sum_range]
      simp only [f,Fin.ofNat_val_eq_self]
      refine Fintype.sum_equiv p _ _ fun i => ?_
      rw [ok.comm _ (p 14),ok.comm _ (p 15)]
      rfl
    have low : shared a b true = ∑ i ∈ range 14, f i := by
      change bits (a &&& b) = _
      refine sum_congr rfl fun i hi => ?_
      unfold f
      rw [← h,← h,old_a (mem_range.mp hi),old_b (mem_range.mp hi)]
      simp [tbit_eq_testBit]
    rw [low]
    exact (sum_le_sum_of_subset (range_mono (by decide : 14 ≤ 16))).trans
      (full16.le.trans (pages_le ok hv))

def upperSix (R : ℕ) := gather (gate 14 (parallelBits 14 R) 6) 14

theorem upperSix_at (R i : ℕ) : (upperSix R).testBit i = decide (i < 14 ∧ 6 ≤ bits (slot 16 R i)) := by
  unfold upperSix
  rw [gather_bit]
  by_cases h : i < 14
  · rw [gate_at (parallel_bits _ _) (by decide) (by decide) h]
    split <;> simp_all
  · simp [h]

def extreme (lo hi x y : ℕ) := Nat.lor
  (Nat.xor lo (Nat.land lo (Nat.land x y))) (Nat.land hi (Nat.lor x y))

def extra (m R x y : ℕ) := extreme (scale m (belowDegree R 3)) (scale m (upperSix R)) x y

theorem extra_slot {m i : ℕ} (R x y : ℕ) (hi : i < m) :
    slot 16 (extra m R x y) i =
      extreme (belowDegree R 3) (upperSix R) (slot 16 x i) (slot 16 y i) := by
  have a : belowDegree R 3 < 65536 := (gather_small _).trans (by decide)
  have b : upperSix R < 65536 := (gather_small _).trans (by decide)
  let u := scale m (belowDegree R 3)
  let v := scale m (upperSix R)
  change slot 16 ((u ^^^ (u &&& (x &&& y))) ||| (v &&& (x ||| y))) i = _
  rw [slot_or,slot_xor,slot_and,slot_and,slot_and,slot_or]
  unfold u v
  rw [read_scale a hi,read_scale b hi]
  rfl

theorem extra_bound (m R x y : ℕ) : Lanes m (extra m R x y) 16383
    (slot 16 (extra m R x y)) := by
  intro i hi
  refine ⟨rfl,?_⟩
  rw [extra_slot _ _ _ hi]
  apply Nat.le_of_lt_succ
  change extreme _ _ _ _ < 2^14
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro j
  change ((((belowDegree R 3 ^^^ (belowDegree R 3 &&& (_ &&& _))) |||
      (upperSix R &&& (_ ||| _)))) >>> 14).testBit j = _
  simp [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,upperSix_at,
    below_at R _ (by decide : 3 ≤ 32768)]

def stronger (P : Patch) (R M T m x y : ℕ) (e : Bool) :=
  Nat.land (n4 P R M T m x y e)
    (Nat.land (within m (sharedVector m x y e) 0 2) (within m (extra m R x y) 0 0))

theorem stronger_at {m j x y : ℕ} (hj : j < m) (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad)
    (h : ∀ i l, full P (slot 16 x j) (slot 16 y j) e i l = A (p i) (p l)) :
    (slot 16 (stronger P R M T m x y e) j).testBit 0 = true := by
  have hs' := within_at (lo := 0) (hi := 2) (shared_lanes m x y e)
    (by decide) (by decide) hj (Nat.zero_le _) (small_shared ok h)
  have hh : slot 16 (extra m R x y) j = 0 := by
    rw [extra_slot _ _ _ hj]
    apply Nat.eq_of_testBit_eq
    intro i
    change ((belowDegree R 3 ^^^ (belowDegree R 3 &&& (_ &&& _))) |||
      (upperSix R &&& (_ ||| _))).testBit i = _
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,upperSix_at,
      below_at R _ (by decide : 3 ≤ 32768),Nat.zero_testBit]
    by_cases hi : i < 14
    · have hdeg := ok.degrees (p (Fin.ofNat 16 i))
      have s : Simple (full P (slot 16 x j) (slot 16 y j) e) :=
        ⟨fun i => (h i i).trans (ok.diag _),fun i l => (h i l).trans ((ok.comm _ _).trans (h l i).symm)⟩
      rw [←deg_under h,old_degree hp hs s hi] at hdeg
      simp only [one,tbit_eq_testBit] at hdeg
      cases ex : (slot 16 x j).testBit i <;> cases ey : (slot 16 y j).testBit i <;>
        simp [ex,ey,hi] at hdeg ⊢ <;> omega
    · simp [hi]
  have he := within_at (lo := 0) (hi := 0) (extra_bound m R x y)
    (by decide) (by decide) hj (Nat.zero_le _) hh.le
  change (slot 16 (n4 P R M T m x y e &&& (within m (sharedVector m x y e) 0 2 &&&
    within m (extra m R x y) 0 0)) j).testBit 0 = true
  rw [slot_and,slot_and,hs',he,Nat.testBit_and,n4_at hj hp hs ok h]
  rfl

#print axioms stronger_at
end N16.Graph.Tail
