module
public import CAP.Core.Packed
public import N11.ParallelResearch1.Circ.EnumKernel

/-!
# Constant-size queries on a partially exposed link

The lower seven bits of an entry are the possible final degrees.
Bit seven tests equality with the distinguished star when the exposed
link is complete. Two nibbles give the range of 3D minus the number
of link edges. The remaining bits encode possible attachment masks.
-/
@[expose] public section
namespace N16.Graph.LinkTable
open CAP N11.Circ

structure Table where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  pages : Nat
  codes : Nat
  pool : Nat
  terminal : Nat
  last : Nat

def degrees (row : Nat) : Nat := Nat.land row 127
def tied (row : Nat) : Bool := tbit row 7
def lower (row : Nat) : Nat := Nat.land (Nat.shiftRight row 8) 15
def upper (row : Nat) : Nat := Nat.land (Nat.shiftRight row 12) 15
def next (row : Nat) : Nat := Nat.shiftRight row 16

/-- The induced graph uses the ordinary triangular numbering starting
at zero. The low bit in Z refers to the first known neighbour. -/
def lookup (T : Table) (d G Z : Nat) : Nat :=
  match d with
  | 0 => T.d0
  | 1 => slot 32 T.d1 Z
  | 2 => slot 32 T.d2 (Nat.lor G (Nat.shiftLeft Z 1))
  | 3 => slot 32 T.d3 (Nat.lor G (Nat.shiftLeft Z 3))
  | 4 => slot 32 T.d4 (Nat.lor G (Nat.shiftLeft Z 6))
  | 5 => slot 48 T.pool (slot 9 T.codes (Nat.add (Nat.shiftLeft (slot 8 T.pages G) 5) Z))
  | 6 => slot 16 T.last (slot 2 T.terminal G)
  | _ => 0

end N16.Graph.LinkTable
