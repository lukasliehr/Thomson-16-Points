module
public import N16.Graph.Tail.Product

/-!
# Exact parallel small-integer arithmetic

A lane holds a nonnegative integer in a 16-bit slot. Carries between
lanes are ruled out for every update, including unselected pairs of
projections and the unused part of each period.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset

/-- All lanes below m of x have the indicated values, uniformly bounded. -/
def Lanes (m x b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ j < m, slot 16 x j = f j ∧ f j ≤ b

variable {m x y b c i : ℕ} {f g : ℕ → ℕ}

theorem Lanes.read (h : Lanes m x b f) (hi : i < m) : slot 16 x i = f i := (h i hi).1
theorem Lanes.le (h : Lanes m x b f) (hi : i < m) : f i ≤ b := (h i hi).2

theorem Lanes.mono (h : Lanes m x b f) (le : b ≤ c) : Lanes m x c f :=
  fun _ hi => ⟨h.read hi,(h.le hi).trans le⟩

theorem Lanes.add (h : Lanes m x b f) (k : Lanes m y c g) (cap : b+c < 65536) :
    Lanes m (x+y) (b+c) (fun i => f i + g i) := by
  have sm (i : ℕ) (hi : i < m) : 1*slot 16 x i + 1*slot 16 y i + 0 < 2^16 := by
    rw [h.read hi,k.read hi,one_mul,one_mul,add_zero]
    exact lt_of_le_of_lt (Nat.add_le_add (h.le hi) (k.le hi)) cap
  intro i hi
  refine ⟨?_,Nat.add_le_add (h.le hi) (k.le hi)⟩
  simpa only [one_mul,zero_mul,add_zero,h.read hi,k.read hi] using
    slot_linear _ _ _ _ _ _ _ (by decide : 0 < 16) sm hi

theorem Lanes.zero (m : ℕ) : Lanes m 0 0 (fun _ => 0) := by
  intro i hi
  simp [slot_eq]

theorem Lanes.const {t : ℕ} (ht : t < 65536) (m : ℕ) :
    Lanes m (t * ones 16 m) t (fun _ => t) := by
  intro i hi
  rw [ones_eq _ _ (by decide),← packSum_const,slot_packSum _ _ _ (fun _ _ => ht) i hi]
  exact ⟨rfl,le_rfl⟩

theorem read_one (h : i < m) : slot 16 (ones 16 m) i = 1 := by
  simpa only [one_mul] using (Lanes.const (by decide : 1 < 65536) m).read h

theorem test_slot {w : ℕ} (a j : ℕ) (hi : i < w) :
    (slot w a j).testBit i = a.testBit (w*j+i) := by
  rw [slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [hi,add_comm]

def tap (m x i : ℕ) := Nat.land (Nat.shiftRight x i) (ones 16 m)

def one (b : Bool) : ℕ := if b then 1 else 0

theorem tap_lanes (m x : ℕ) (hi : i < 16) :
    Lanes m (tap m x i) 1 (fun j => one (tbit (slot 16 x j) i)) := by
  intro j hj
  change slot 16 ((x >>> i) &&& ones 16 m) j = _ ∧ _
  dsimp only
  rw [slot_and,read_one hj,tbit_eq_testBit,test_slot _ _ hi]
  have hb : (slot 16 (x >>> i) j).testBit 0 = x.testBit (16*j+i) := by
    rw [test_slot _ _ (by decide : 0 < 16),Nat.testBit_shiftRight,add_zero,add_comm]
  rw [← hb]
  generalize slot 16 (x >>> i) j = a
  have hand : a &&& 1 = a % 2 := Nat.and_two_pow_sub_one_eq_mod a 1
  rw [hand,Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero,Nat.div_one,one,decide_eq_true_eq]
  split <;> omega

theorem and_lanes {F G : ℕ → Bool} (h : Lanes m x 1 (fun j => one (F j)))
    (k : Lanes m y 1 (fun j => one (G j))) :
    Lanes m (x &&& y) 1 (fun j => one (F j && G j)) := by
  intro j hj
  dsimp only
  rw [slot_and,h.read hj,k.read hj]
  cases F j <;> cases G j <;> decide

def sumN (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z => Nat.add z (f i))

theorem sum_lanes {n l : ℕ} {X : ℕ → ℕ} {F : ℕ → ℕ → ℕ}
    (cap : n*l < 65536) (step : ∀ i < n, Lanes m (X i) l (F i)) :
    Lanes m (sumN X n) (n*l) (fun j => ∑ i ∈ range n, F i j) := by
  induction n with
  | zero =>
    simp only [sumN,range_zero,sum_empty,zero_mul]
    exact Lanes.zero m
  | succ n ih =>
    rw [Nat.succ_mul] at cap
    have a := ih (by omega) (fun i hi => step i (by omega))
    have z := a.add (step n (by omega)) cap
    rw [show sumN X (n+1) = sumN X n + X n from rfl]
    simpa only [Nat.succ_mul,sum_range_succ] using z

def bits (x : ℕ) : ℕ := ∑ i ∈ range 14, one (tbit x i)

def parallelBits (m x : ℕ) := sumN (tap m x) 14

theorem parallel_bits (m x : ℕ) :
    Lanes m (parallelBits m x) 14 (fun j => bits (slot 16 x j)) :=
  sum_lanes (l := 1) (by decide) (fun _ hi => tap_lanes _ _ (by omega))

def both (P : Patch) (x : ℕ) : ℕ :=
  ∑ j ∈ range 14, ∑ i ∈ range j,
    if adjG P.edges i j then one (tbit x i && tbit x j) else 0

def innerTerms (P : Patch) (m x j i : ℕ) :=
  cond (adjG P.edges i j) (Nat.land (tap m x i) (tap m x j)) 0

def parallelEdges (P : Patch) (m x : ℕ) :=
  sumN (fun j => sumN (innerTerms P m x j) j) 14

theorem parallel_edges (P : Patch) (m x : ℕ) :
    Lanes m (parallelEdges P m x) 196 (fun k => both P (slot 16 x k)) := by
  apply sum_lanes (l := 14) (n := 14) (by decide)
  intro j hj
  refine Lanes.mono (b := j*1) ?_ (by omega)
  apply sum_lanes (l := 1) (by omega)
  intro i hi
  unfold innerTerms
  cases h : adjG P.edges i j with
  | false => simpa only [cond_false,Bool.false_eq_true,if_false] using
      (Lanes.zero m).mono (by decide : 0 ≤ 1)
  | true =>
    simp only [cond_true,if_true]
    exact and_lanes (tap_lanes m x (show i < 16 by omega)) (tap_lanes m x (show j < 16 by omega))

end N16.Graph.Tail
