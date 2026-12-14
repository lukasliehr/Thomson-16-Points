module
public import N16.Graph.Tail.Lanes

/-!
# Filtering the last two projections by the aggregate counts
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset

theorem slot_xor (w x y i : ℕ) :
    slot w (x ^^^ y) i = slot w x i ^^^ slot w y i := by
  rw [slot_eq,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,slot_eq,slot_eq]

def gate (m x k : ℕ) :=
  tap m (Nat.add x (Nat.mul (Nat.sub 32768 k) (ones 16 m))) 15

def within (m x lo hi : ℕ) :=
  Nat.land (gate m x lo) (Nat.xor (ones 16 m) (gate m x (Nat.succ hi)))

variable {m x y b c k j lo hi : ℕ} {f g : ℕ → ℕ}

theorem gate_at (h : Lanes m x b f) (small : b < 32768) (hk : k ≤ 32768) (hj : j < m) :
    slot 16 (gate m x k) j = if k ≤ f j then 1 else 0 := by
  have hc := Lanes.const (show 32768-k < 65536 by omega) m
  have hs := h.add hc (by omega)
  unfold gate
  rw [(tap_lanes m _ (show 15 < 16 by decide)).read hj]
  change one (tbit (slot 16 (x + (32768-k)*ones 16 m) j) 15) = _
  rw [hs.read hj,tbit_eq_testBit,Nat.testBit_eq_decide_div_mod_eq]
  have := h.le hj
  simp only [one,decide_eq_true_eq]
  norm_num
  split_ifs <;> omega

theorem within_at (h : Lanes m x b f) (small : b < 32768) (hhi : hi < 32768)
    (hj : j < m) (hl : lo ≤ f j) (hu : f j ≤ hi) :
    slot 16 (within m x lo hi) j = 1 := by
  change slot 16 (gate m x lo &&& (ones 16 m ^^^ gate m x (hi+1))) j = 1
  rw [slot_and,slot_xor,read_one hj,gate_at h small (k := lo) (by omega) hj,
    gate_at h small (k := hi+1) (by omega) hj,if_pos hl,if_neg (by omega)]
  rfl

def invert (m x : ℕ) := Nat.xor (Nat.mul 31 (ones 16 m)) x

theorem inverted (h : Lanes m x 28 f) :
    Lanes m (invert m x) 31 (fun i => 31 - f i) := by
  intro i hi
  change slot 16 ((31 * ones 16 m) ^^^ x) i = 31 - f i ∧ _
  rw [slot_xor,(Lanes.const (by decide : 31 < 65536) m).read hi,h.read hi]
  have hh : ∀ i : Fin 29, (31 : ℕ) ^^^ i.val = 31 - i.val := by decide +kernel
  exact ⟨hh ⟨f i,Nat.lt_succ_of_le (h.le hi)⟩, Nat.sub_le _ _⟩

def shared (a b : ℕ) (e : Bool) : ℕ := if e then bits (a &&& b) else 0

def added (P : Patch) (a b : ℕ) (e : Bool) : ℕ := both P a + both P b + shared a b e

def power (P : Patch) (a b : ℕ) (e : Bool) : ℕ :=
  added P a b e + 2 * (31 - (bits a + bits b))

def sharedVector (m x y : ℕ) (e : Bool) :=
  cond e (parallelBits m (Nat.land x y)) 0

def powerVector (P : Patch) (m x y : ℕ) (e : Bool) :=
  let v := Nat.add (parallelBits m x) (parallelBits m y)
  let t := Nat.add (Nat.add (parallelEdges P m x) (parallelEdges P m y)) (sharedVector m x y e)
  Nat.add t (Nat.mul 2 (invert m v))

theorem shared_lanes (m x y : ℕ) (e : Bool) :
    Lanes m (sharedVector m x y e) 14
      (fun j => shared (slot 16 x j) (slot 16 y j) e) := by
  cases e with
  | false => exact (Lanes.zero m).mono (by decide)
  | true =>
    unfold shared
    simp only [if_true,← slot_and]
    exact parallel_bits m (x &&& y)

theorem power_lanes (P : Patch) (m x y : ℕ) (e : Bool) :
    Lanes m (powerVector P m x y e) 468
      (fun j => power P (slot 16 x j) (slot 16 y j) e) := by
  have h₁ := (parallel_bits m x).add (parallel_bits m y) (by decide)
  have h₂ := inverted h₁
  have h₃ := ((parallel_edges P m x).add (parallel_edges P m y) (by decide)).add
    (shared_lanes m x y e) (by decide)
  have h₄ := h₃.add (h₂.add h₂ (by decide)) (by decide)
  unfold powerVector power added
  simp only [show ∀ x : ℕ, Nat.mul 2 x = x+x from fun _ => two_mul _,two_mul]
  exact h₄

def localScreen (P : Patch) (m x y M T : ℕ) (e : Bool) :=
  let d := one e
  let C := Nat.add M d
  let D := Nat.add (Nat.mul 2 C) 6
  let a := parallelBits m x
  let b := parallelBits m y
  Nat.land (Nat.land
    (within m a (Nat.sub 4 d) (Nat.sub 6 d))
    (within m b (Nat.sub 4 d) (Nat.sub 6 d)))
    (Nat.land (within m (Nat.add a b) (Nat.sub 36 C) (Nat.sub 42 C))
      (within m (powerVector P m x y e) (Nat.sub D T) (Nat.sub (Nat.succ D) T)))

structure Numeric (P : Patch) (a b M T : ℕ) (e : Bool) : Prop where
  fst : 4 ≤ bits a + one e ∧ bits a + one e ≤ 6
  snd : 4 ≤ bits b + one e ∧ bits b + one e ≤ 6
  ed : 36 ≤ M + bits a + bits b + one e ∧ M + bits a + bits b + one e ≤ 42
  tr : T + added P a b e + 56 = 2 * (M + bits a + bits b + one e) ∨
       T + added P a b e + 55 = 2 * (M + bits a + bits b + one e)

set_option maxHeartbeats 600000 in
theorem screen_at {P : Patch} {M T : ℕ} {e : Bool} (hj : j < m)
    (h : Numeric P (slot 16 x j) (slot 16 y j) M T e) :
    slot 16 (localScreen P m x y M T e) j = 1 := by
  obtain ⟨a,b,c,t⟩ := h
  have ha := parallel_bits m x
  have hb := parallel_bits m y
  have hc := ha.add hb (by decide)
  have hd := power_lanes P m x y e
  have h₁ := within_at (lo := 4-one e) (hi := 6-one e) ha (by decide) (by omega) hj
    (by omega) (by omega)
  have h₂ := within_at (lo := 4-one e) (hi := 6-one e) hb (by decide) (by omega) hj
    (by omega) (by omega)
  have h₃ := within_at (lo := 36-(M+one e)) (hi := 42-(M+one e)) hc (by decide)
    (by omega) hj (by omega) (by omega)
  have h₄ := within_at (lo := 2*(M+one e)+6-T) (hi := 2*(M+one e)+6+1-T)
    hd (by decide) (by omega) hj (by unfold power; omega) (by unfold power; omega)
  change slot 16 ((within m (parallelBits m x) (4-one e) (6-one e) &&&
    within m (parallelBits m y) (4-one e) (6-one e)) &&&
    (within m (parallelBits m x + parallelBits m y) (36-(M+one e)) (42-(M+one e)) &&&
    within m (powerVector P m x y e) (2*(M+one e)+6-T) (2*(M+one e)+6+1-T))) j = 1
  rw [slot_and,slot_and,slot_and,h₁,h₂,h₃,h₄]
  rfl

#print axioms screen_at
end N16.Graph.Tail
