module
public import N16.Zonal.Leaf

/-! # Kernel evidence for an interval tree

A proof of `Closed T B R` contains an accepted leaf or the two accepted
children of one split. The low and high five-bit fields encode the first
and last elementary intervals, both included.
-/
@[expose] public section
namespace N16.Zonal
open CAP

def edit (R j v : Nat) : Nat :=
  Nat.add (Nat.land R (mask (Nat.mul 5 j)))
    (Nat.shiftLeft (Nat.add v (Nat.shiftLeft (Nat.shiftRight R (Nat.mul 5 (Nat.succ j))) 5))
      (Nat.mul 5 j))

def leftChild (R i j cut : Nat) : Nat :=
  edit R (Nat.succ (Nat.mul 2 (toPair i j))) (Nat.pred cut)

def rightChild (R i j cut : Nat) : Nat :=
  edit R (Nat.mul 2 (toPair i j)) cut

def full : Nat := Nat.mul 992 (ones 10 120)

inductive Closed (T : Nat → Table) (B : Nat) : Nat → Prop
  | leaf (R F P : Nat) (ok : leafOK T B R F P = true) : Closed T B R
  | split (R i j cut : Nat) (valid : i < j ∧ j < 16 ∧ 0 < cut ∧ cut < 32)
      (left : Closed T B (leftChild R i j cut)) (right : Closed T B (rightChild R i j cut)) :
      Closed T B R

end N16.Zonal
