module
public import N16.Zonal.Kernel

/-!
# Single-box proof data and checker

The point layout is one 16-bit biased digit for each of the 16 points
in each of the 21 rows. An interval is a pair of 5-bit indices. Both
indices are inclusive, so 0 and 31 select all 32 elementary segments.
-/

@[expose] public section
namespace N16.Zonal
open CAP CAP.Wsos

def offset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 12
  | 3 => 16
  | _ => 19

def numRows : Nat → Nat
  | 0 => 9
  | 1 => 3
  | 2 => 4
  | 3 => 3
  | _ => 2

def factor (F d k i : Nat) : Nat :=
  slot 16 F (Nat.add (Nat.mul 16 (Nat.add (offset d) k)) i)

def toPair (i j : Nat) := Nat.add (Nat.div (Nat.mul j (Nat.pred j)) 2) i

noncomputable def plus (F i j d : Nat) : Nat :=
  Nat.add (Nat.shiftLeft 1 34) (sumN (fun k =>
    Nat.add (Nat.mul (factor F d k i) (factor F d k j)) (Nat.shiftLeft 1 30)) (numRows d))

noncomputable def minus (F i j d : Nat) : Nat :=
  Nat.shiftLeft (sumN (fun k =>
    Nat.add (factor F d k i) (factor F d k j)) (numRows d)) 15

noncomputable def gDigit (F i j d : Nat) : Nat := Nat.sub (plus F i j d) (minus F i j d)

def priceAt (P i j : Nat) : Nat := slot 77 P (toPair i j)
def tag (B i j : Nat) : Nat := slot 4 B (toPair i j)
def lo (R i j : Nat) : Nat := slot 5 R (Nat.mul 2 (toPair i j))
def hi (R i j : Nat) : Nat := Nat.succ (slot 5 R (Nat.succ (Nat.mul 2 (toPair i j))))

noncomputable def diagonal (F : Nat) : Nat :=
  sumN (fun i => sumN (gDigit F i i) 5) 16
noncomputable def total (P : Nat) : Nat :=
  sumN (fun j => sumN (fun i => priceAt P i j) j) 16

noncomputable def budget (F P : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.shiftLeft 92911655303 66)
    (Nat.mul 1000000000 (Nat.add (Nat.shiftLeft 120 76) (Nat.shiftLeft (diagonal F) 36))))
    (Nat.mul 1000000000 (Nat.add (total P) (Nat.shiftLeft 80 70)))

noncomputable def leafOK (T : Nat → Table) (B R F P : Nat) : Bool :=
  budget F P && allN (fun j => allN (fun i =>
    boundOK (T (tag B i j)) (gDigit F i j) (priceAt P i j) (lo R i j) (hi R i j)) j) 16
end N16.Zonal
