module
public import N16.Zonal.Link

/-! # The entire catalogue, in the order of its 256-bit chunks -/

@[expose] public section
namespace N16.Zonal
open N16.Graph

inductive Prefix (T : Nat → Table) (reserved : List Nat) (c : Chunk) : Nat → Prop
  | start : Prefix T reserved c 0
  | keep {n : Nat} (prev : Prefix T reserved c n)
      (named : entry c n ∈ reserved) : Prefix T reserved c (n+1)
  | exclude {n : Nat} (prev : Prefix T reserved c n)
      (key B : Nat) (h : entry c n = key) (check : graphFits key B = true)
      (tree : Closed T B full) : Prefix T reserved c (n+1)

inductive Collection (T : Nat → Table) (reserved : List Nat) : List Chunk → Prop
  | empty : Collection T reserved []
  | next {c : Chunk} {s : List Chunk} (head : Prefix T reserved c c.1)
      (tail : Collection T reserved s) : Collection T reserved (c :: s)
  | append {a b : List Chunk} (l : Collection T reserved a) (r : Collection T reserved b) :
      Collection T reserved (a ++ b)

end N16.Zonal
