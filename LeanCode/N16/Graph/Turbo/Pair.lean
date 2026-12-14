module
public import N16.Graph.Turbo.Board

/-!
# Relabel the value board and its mask in one operation

A switch changes only entries from its marked lower and upper endpoints.
All shifts stay inside the addressed 256-bit board. Applying the same
switch to the two consecutive boards thus amounts to a single switch
with a repeated mask.
-/

@[expose] public section

namespace N16.Graph.Turbo
open CAP N11.Circ Tail
set_option maxHeartbeats 1200000

def pair (x y : ℕ) := Nat.lor x (Nat.shiftLeft y 256)

theorem low_bit {i : ℕ} (x y : ℕ) (h : i < 256) : (pair x y).testBit i = x.testBit i := by
  change (x ||| y <<< 256).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false h.not_ge,Bool.false_and,Bool.or_false]

theorem high_bit {i x : ℕ} (y : ℕ) (hx : x < 2^256) (h : 256 ≤ i) :
    (pair x y).testBit i = y.testBit (i-256) := by
  change (x ||| y <<< 256).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true h,Bool.true_and,
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) h)),Bool.false_or]

theorem pair_left {x : ℕ} (hx : x < 2^256) (y : ℕ) : must (pair x y) = x := by
  change (x ||| y <<< 256) &&& mask 256 = _
  rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.or_mod_two_pow,Nat.mod_eq_of_lt hx,
    Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.or_zero]

theorem pair_right {x : ℕ} (hx : x < 2^256) (y : ℕ) : care (pair x y) = y := by
  change (x ||| y <<< 256) >>> 256 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.or_div_two_pow,Nat.div_eq_of_lt hx,Nat.zero_or,
    Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem pair_split (c : ℕ) : pair (must c) (care c) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i 256 with h|h
  · rw [low_bit _ _ h]
    change (c &&& mask 256).testBit _ = _
    rw [Nat.testBit_and,mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.and_true]
  · rw [high_bit _ (must_small c) h]
    change (c >>> 256).testBit _ = _
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le h]

theorem shift_pair (x y d : ℕ) : pair x y <<< d = pair (x <<< d) (y <<< d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((x ||| y <<< 256) <<< d).testBit i = ((x <<< d) ||| (y <<< d) <<< 256).testBit i
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : d+256 ≤ i
  · rw [decide_eq_true (by omega : i≥d),decide_eq_true (by omega : i≥256),
      decide_eq_true (by omega : i-d≥256),decide_eq_true (by omega : i-256≥d),
      show i-d-256 = i-256-d by omega]
    simp
  · rw [decide_eq_false (by omega : ¬ i-d≥256)]
    by_cases h₁ : i ≥ 256
    · rw [decide_eq_false (by omega : ¬ i-256≥d)]
      simp
    · simp [h₁]

structure Inside (m d : ℕ) : Prop where
  low : m < 2^256
  up : m <<< d < 2^256

theorem Inside.cap {m d i : ℕ} (h : Inside m d) (hm : m.testBit i = true) : i+d<256 := by
  by_contra! hge
  have hh := Nat.testBit_lt_two_pow (h.up.trans_le (Nat.pow_le_pow_right (by decide) hge))
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : i+d≥d),Nat.add_sub_cancel,hm] at hh
  exact Bool.false_ne_true hh.symm

def delta (x m k : ℕ) := m &&& (x ^^^ (x >>> k))

theorem delta_pair {m d x : ℕ} (h : Inside m d) (hx : x < 2^256) (y : ℕ) :
    delta (pair x y) (pair m m) d = pair (delta x m d) (delta y m d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i 256 with hi|hi
  · rw [low_bit _ _ hi]
    simp only [delta,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      low_bit _ _ hi]
    cases he : m.testBit i
    · simp
    rw [low_bit x y (by have := h.cap he;omega)]
  · rw [high_bit _ (lt_of_le_of_lt (show delta x m d ≤ m from Nat.and_le_left) h.low) hi]
    simp only [delta,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      high_bit _ h.low hi,high_bit _ hx hi,high_bit y hx (show 256 ≤ d+i by omega),
      show d+i-256=d+(i-256) by omega]

theorem delta_small {m d : ℕ} (h : Inside m d) (x : ℕ) : Inside (delta x m d) d := by
  have he : delta x m d ≤ m := Nat.and_le_left
  refine ⟨he.trans_lt h.low,?_⟩
  apply lt_of_le_of_lt _ h.up
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_right _ he

theorem xor_low {x y : ℕ} (hx : x < 2^256) (hy : y < 2^256) : x ^^^ y < 2^256 := by
  apply lt_of_shiftRight_eq_zero
  rw [Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
  rfl

theorem xor_pair {x y : ℕ} (hx : x < 2^256) (hy : y < 2^256) (a b : ℕ) :
    pair x a ^^^ pair y b = pair (x ^^^ y) (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases lt_or_ge i 256 with hi|hi
  · rw [low_bit _ _ hi,low_bit _ _ hi,low_bit _ _ hi,Nat.testBit_xor]
  · rw [high_bit _ hx hi,high_bit _ hy hi,high_bit _ (xor_low hx hy) hi,Nat.testBit_xor]

theorem swap_low {m d x : ℕ} (h : Inside m d) (hx : x < 2^256) : swap x m d < 2^256 :=
  xor_low hx (xor_low (delta_small h x).low (delta_small h x).up)

theorem swap_pair {m d x : ℕ} (h : Inside m d) (hx : x < 2^256) (y : ℕ) :
    swap (pair x y) (pair m m) d = pair (swap x m d) (swap y m d) := by
  have lo := delta_small h x
  change pair x y ^^^ (delta (pair x y) (pair m m) d ^^^
    (delta (pair x y) (pair m m) d <<< d)) = _
  rw [delta_pair h hx,shift_pair,xor_pair lo.low lo.up,xor_pair hx (xor_low lo.low lo.up)]
  rfl

theorem inside_of {m d : ℕ} (hm : m < 2^256)
    (step : ∀ i j : ℕ, i < 16 → j < 16 → m.testBit (16*i+j) = true → 16*i+j+d < 256) :
    Inside m d := by
  refine ⟨hm,?_⟩
  apply lt_of_shiftRight_eq_zero
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff]
  rintro ⟨ha,hb⟩
  have h : 256+k-d < 256 := by
    by_contra! hge
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (hm.trans_le (Nat.pow_le_pow_right (by decide) hge))).symm.trans hb)
  have hc := step ((256+k-d)/16) ((256+k-d)%16) (by omega) (by omega)
  rw [Nat.div_add_mod] at hc
  specialize hc hb
  omega

theorem inside_cols {d r : ℕ} (hd : 0 < d) (h : good d r = true) : Inside (cols r) d := by
  have hr := low_small h hd
  apply inside_of
  · change r * ones 16 16 < _
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => by omega)
  intro i j hi hj he
  rw [col_wire hr hi hj] at he
  have := rise h he
  omega

theorem inside_rows {d r : ℕ} (hd : 0 < d) (h : good d r = true) : Inside (rows r) (16*d) := by
  apply inside_of
  · change 65535 * down r < _
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 65535 (show down r ≤ ones 16 16 from Nat.and_le_right))
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => by decide)
  intro i j hi hj he
  rw [row_wire (low_small h hd) hi hj] at he
  have := rise h he
  omega

end N16.Graph.Turbo
