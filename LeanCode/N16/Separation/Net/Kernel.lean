module
public import CAP.Core.Packed

/-!
# Integer subdivision of a trivariate Bernstein net

The lower bounds for the polynomial and for the negative of the constraint
are consecutive cubic arrays, both biased by the same power of two.
Every de Casteljau average is rounded down in its own digit.
-/
@[expose] public section
namespace N16.Separation.Net
open CAP

structure Params where
  d : Nat
  w : Nat
  b : Nat

namespace Params

def size (P : Params) : Nat := Nat.succ P.d
def count (P : Params) : Nat := Nat.mul (Nat.mul P.size P.size) P.size
def total (P : Params) : Nat := Nat.mul 2 P.count
def bits (P : Params) : Nat := Nat.mul P.w P.count
def bias (P : Params) : Nat := Nat.shiftLeft 1 P.b
def top (P : Params) : Nat := Nat.shiftLeft 1 (Nat.pred P.w)

def cap (P : Params) : Nat := Nat.mul (mask (Nat.succ P.b)) (ones P.w P.total)
def fits (P : Params) (x : Nat) : Bool := Nat.beq (Nat.land x P.cap) x
def stride (P : Params) : Nat → Nat
  | 0 => 1
  | 1 => P.size
  | _ => Nat.mul P.size P.size

def step (P : Params) (a : Nat) : Nat := Nat.mul P.w (P.stride a)
def first (P : Params) (a : Nat) : Nat :=
  Nat.mul (mask (P.step a))
    (ones (Nat.mul (P.step a) P.size) (Nat.div P.total (Nat.mul (P.stride a) P.size)))

def layer (P : Params) (a : Nat) (left : Bool) (n : Nat) : Nat :=
  Nat.shiftLeft (P.first a) (Nat.mul (P.step a) (cond left (Nat.sub P.d n) n))

def blur (P : Params) (a : Nat) (left : Bool) (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add x
    (cond left (Nat.shiftLeft x (P.step a)) (Nat.shiftRight x (P.step a)))) 1) P.cap

def run (P : Params) (a : Nat) (left : Bool) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => Nat.land x (P.layer a left 0))
    (fun n ih x => Nat.lor (Nat.land x (P.layer a left (Nat.succ n))) (ih (P.blur a left x)))

def split (P : Params) (a : Nat) (left : Bool) (x : Nat) : Nat := P.run a left P.d x

def ge (P : Params) (x c e : Nat) : Bool :=
  let off := Nat.mul (Nat.add c e) P.bias
  let hi := Nat.mul P.top (ones P.w P.count)
  let y := Nat.add (Nat.add (Nat.mul c (Nat.land x (mask P.bits))) (Nat.mul e (Nat.shiftRight x P.bits)))
    (Nat.mul (Nat.sub P.top off) (ones P.w P.count))
  Nat.blt 0 c && Nat.ble off P.top && Nat.beq (Nat.land y hi) hi

end Params

inductive Tree where
  | leaf (c e : Nat)
  | fork (axis : Nat) (l r : Tree)

noncomputable def check (P : Params) : Tree → Nat → Bool :=
  Tree.rec (motive := fun _ => Nat → Bool) (fun c e x => P.fits x && P.ge x c e)
    (fun a _ _ l r x => P.fits x && l (P.split a true x) && r (P.split a false x))

noncomputable def ok (P : Params) (tree : Tree) (x : Nat) : Bool :=
  Nat.ble (Nat.add P.b 2) P.w && check P tree x

end N16.Separation.Net
