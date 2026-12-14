module

public import N16.Cover.Kernel

/-!
# Compact contact graph keys

A key stores sixteen adjacency rows, with row zero the most significant
and bit j of row i indicating incidence with j. A chunk is the length
and a natural packing keys in ascending order in 256-bit slots.
-/

@[expose] public section

namespace N16.Graph
open CAP N16.Cover

def edge (k i j : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight k (Nat.add (Nat.mul 16 (Nat.sub 15 i)) j)) 1) 1

abbrev Chunk := Nat × Nat

def entry (c : Chunk) (i : Nat) := slot 256 c.2 i

def lastKey (c : Chunk) := entry c (Nat.pred c.1)

noncomputable def orderedChunk (c : Chunk) (prev : Nat) : Bool :=
  Nat.blt 0 c.1 && Nat.blt prev (entry c 0) &&
  every (fun i => Nat.blt (entry c i) (entry c (Nat.succ i))) (Nat.pred c.1)

noncomputable def ordered : List Chunk → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun c _ ih prev => orderedChunk c prev && ih (lastKey c))

noncomputable def count : List Chunk → Nat :=
  List.rec 0 (fun c _ n => Nat.add c.1 n)

def located (cs : List Chunk) (k row col : Nat) : Bool :=
  match cs[row]? with
  | none => false
  | some c => Nat.blt col c.1 && Nat.beq (entry c col) k

/-- All 120 pair designations for the box in the order of its labels. -/
noncomputable def labelOk (B : Box) (k g r : Nat) : Bool :=
  permOk g r && every (fun j => every (fun i =>
    cond (edge k (image g i) (image g j))
      (Nat.beq (low B i j) 13000 && Nat.beq (high B i j) 17600)
      (Nat.beq (low B i j) 0 && Nat.beq (high B i j) 13000)) j) 16

end N16.Graph
