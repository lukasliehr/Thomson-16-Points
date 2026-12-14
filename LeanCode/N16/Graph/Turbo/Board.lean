module
public import N16.Graph.Turbo.Unroll
public import N16.Graph.Turbo.Wild

/-! # A factored form of the final board tests -/

@[expose] public section

namespace N16.Graph.Turbo
open CAP N11.Circ Tail Fan.Prune
set_option maxHeartbeats 1500000

def upper (R d : ℕ) := compress (gate 14 (weight 14 R) d)
def lower (R d : ℕ) := compress (Nat.xor (ones 16 14) (gate 14 (weight 14 R) d))

theorem lower_eq (R d : ℕ) : lower R d = belowDegree R d := by
  rw [lower,compress_eq,weight_eq]
  rfl

theorem upper5_eq (R : ℕ) : upper R 5 = oldHigh R := by
  rw [upper,compress_eq,weight_eq]; rfl

theorem upper6_eq (R : ℕ) : upper R 6 = upperSix R := by
  rw [upper,compress_eq,weight_eq]; rfl

theorem lower4_eq (R : ℕ) : lower R 4 = oldLow R := lower_eq R 4

def cheap (R m x y : ℕ) :=
  let no := miss (scale m (lower R 4)) (scale m (upper R 5)) x y
  Nat.land (within m no 0 0) (compareRows m x y)

def sharedVec (m x y : ℕ) (e : Bool) :=
  cond e (weight m (Nat.land x y)) 0

def values (m x y a b u v : ℕ) (e : Bool) :=
  let z := Nat.add a b
  let t := Nat.add (Nat.add u v) (sharedVec m x y e)
  Nat.add t (Nat.mul 2 (invert m z))

def base (M T m x y a b u v : ℕ) (e : Bool) :=
  let d := one e
  let C := Nat.add M d
  let D := Nat.add (Nat.mul 2 C) 6
  Nat.land (Nat.land
    (within m a (Nat.sub 4 d) (Nat.sub 6 d))
    (within m b (Nat.sub 4 d) (Nat.sub 6 d)))
    (Nat.land (within m (Nat.add a b) (Nat.sub 36 C) (Nat.sub 42 C))
      (within m (values m x y a b u v e) (Nat.sub D T) (Nat.sub (Nat.succ D) T)))

def high (R M T m x y a b u v : ℕ) (e : Bool) :=
  let ext := extreme (scale m (lower R 3)) (scale m (upper R 6)) x y
  let s := fourBits (scale m (lower R 3)) (scale m (lower R 4)) (scale m (lower R 5)) x y
  let t := Nat.sub 4 (one e)
  let f := Nat.add (Nat.add (weight m s) (within m a t t)) (within m b t t)
  let caps := capVec m (Nat.add M (one e)) T (Nat.add a b) (values m x y a b u v e) f
  Nat.land caps (Nat.land (within m (sharedVec m x y e) 0 2) (within m ext 0 0))

def filteredBoard (R M T m x y a b u v : ℕ) (e : Bool) :=
  lazyAnd (cheap R m x y)
    (lazyAnd (base M T m x y a b u v e) (high R M T m x y a b u v e))

theorem filter_agrees (P : Patch) (R M T m x y : ℕ) (e : Bool) :
    filteredBoard R M T m x y (parallelBits m x) (parallelBits m y)
      (parallelEdges P m x) (parallelEdges P m y) e = live P R M T m x y e := by
  rw [←filtered_eq]
  unfold filteredBoard filtered
  simp only [cheap,base,high,values,sharedVec,upper5_eq,upper6_eq,
    lower_eq,weight_eq]
  rfl

def combinedBoard (R M T m x y a b u v : ℕ) :=
  Nat.lor (filteredBoard R M T m x y a b u v false)
    (Nat.shiftLeft (filteredBoard R M T m x y a b u v true) 1)

def targetsFast (P : Patch) (R M T n z : ℕ) :=
  hold (weight (Nat.succ n) z) fun a =>
  hold (interior P (Nat.succ n) z) fun c =>
    combinedBoard R M T (size n) (left n z) (right n z)
      (left n a) (right n a) (left n c) (right n c)

theorem agree (P : Patch) (R M T n z : ℕ) :
    targetsFast P R M T n z = targets P R M T (size n) (left n z) (right n z) := by
  rw [targetsFast,hold_eq,hold_eq,weight_eq,interior_eq]
  rw [←left_regular bits_regular,←right_regular bits_regular,
    ←left_regular (edges_regular P),←right_regular (edges_regular P)]
  rw [combinedBoard,filter_agrees,filter_agrees]
  rfl

def terminalTest (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :=
  force (targetsFast P R M T n masks) fun w =>
    cond (Nat.beq w 0) true
      (force (size n) fun m => force (left n masks) fun x => force (right n masks) fun y =>
       Nat.beq (Nat.land w (total lib m x y R data count)) w)

theorem test_eq (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :
    terminalTest lib P R M T n masks count data = fastCheck lib P R M T n masks count data := by
  rw [terminalTest,force_eq,agree,fastCheck,force_eq,force_eq,force_eq,force_eq]
  cases h : Nat.beq (targets P R M T (size n) (left n masks) (right n masks)) 0
  · rw [cond_false,force_eq,force_eq,force_eq]
  · rw [cond_true,force_eq,force_eq,force_eq,Nat.eq_of_beq_eq_true h]
    exact (Nat.beq_eq.mpr (Nat.zero_and _)).symm

#print axioms test_eq
end N16.Graph.Turbo
