module

public import CAP.Core.Packed

/-!
# Integer checks for covers by relabelled boxes

An endpoint t is encoded as 10000 (1 + t), a natural below 32768.
A box packs the lower and upper endpoints in consecutive 15-bit slots
for each pair of labels. A binary split changes exactly one endpoint
per child. Each leaf checks a permutation of all sixteen labels and
containment in a specified member of the target list.
-/

@[expose] public section

namespace N16.Cover

open CAP

abbrev Box := Nat

/-- Position of the lower endpoint of a pair a < b. -/
def pos (a b : Nat) : Nat :=
  Nat.mul 2 (Nat.add (Nat.div (Nat.mul b (Nat.pred b)) 2) a)

def low (B : Box) (a b : Nat) : Nat := slot 15 B (pos a b)

def high (B : Box) (a b : Nat) : Nat := slot 15 B (Nat.succ (pos a b))

/-- Replace one 15-bit slot, leaving all others intact. -/
def put (B : Box) (j v : Nat) : Box :=
  Nat.add (Nat.land B (mask (Nat.mul 15 j)))
    (Nat.shiftLeft
      (Nat.add v (Nat.shiftLeft (Nat.shiftRight B (Nat.mul 15 (Nat.succ j))) 15))
      (Nat.mul 15 j))

noncomputable def every (f : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun k ih => ih && f k)

def image (g i : Nat) : Nat := slot 4 g i

noncomputable def permOk (g r : Nat) : Bool :=
  every (fun i =>
    Nat.beq (image r (image g i)) i && Nat.beq (image g (image r i)) i) 16

/-- The interval of B for the source pair u,v fits in that of C for a,b. -/
def fits (B C : Box) (u v a b : Nat) : Bool :=
  Nat.ble (low C a b) (low B u v) && Nat.ble (high B u v) (high C a b)

noncomputable def subPerm (B C : Box) (g : Nat) : Bool :=
  every (fun b => every (fun a =>
    cond (Nat.blt (image g a) (image g b))
      (fits B C (image g a) (image g b) a b)
      (fits B C (image g b) (image g a) a b)) b) 16

/-- Each branch records its input box as a numeral. The checker verifies
it against the parent, so evaluating a long path never needs to reduce a
long chain of nested bit operations when it tests a leaf. -/
inductive Tree where
  | leaf (idx g r : Nat)
  | split (source : Box) (a b cut : Nat) (left right : Tree)

noncomputable def check (cells : List Box) : Tree → Box → Bool :=
  Tree.rec (motive := fun _ => Box → Bool)
    (fun idx g r B =>
      match cells[idx]? with
      | none => false
      | some C => permOk g r && subPerm B C g)
    (fun S a b cut _ _ l r B =>
      Nat.beq B S && Nat.blt a b && Nat.blt b 16 && Nat.blt cut 32768 &&
      l (put S (Nat.succ (pos a b)) cut) && r (put S (pos a b) cut))

end N16.Cover
