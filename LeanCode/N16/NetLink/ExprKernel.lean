module
public import N16.NetLink.Kernel
public import N16.Separation.Encoding

/-! # Integer polynomial expressions on the three-variable grid -/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos
open N16.Separation (Expr)

def extent (i : Nat) : Expr → Nat
 | .num _ => 0
 | .u => cond (Nat.beq i 0) 1 0
 | .v => cond (Nat.beq i 1) 1 0
 | .t => cond (Nat.beq i 2) 1 0
 | .plus a b | .minus a b => max (extent i a) (extent i b)
 | .times a b => Nat.add (extent i a) (extent i b)

def evalCode (P : Params) : Expr → Signed
  | .num c => (c,0)
  | .u => (Nat.shiftLeft 1 P.W,0)
  | .v => (Nat.shiftLeft 1 (Nat.mul P.W P.k1),0)
  | .t => (Nat.shiftLeft 1 (Nat.mul P.W P.k2),0)
  | .plus a b => plus (evalCode P a) (evalCode P b)
  | .minus a b => plus (evalCode P a) ((evalCode P b).2,(evalCode P b).1)
  | .times a b =>
    (Nat.add (Nat.mul (evalCode P a).1 (evalCode P b).1) (Nat.mul (evalCode P a).2 (evalCode P b).2),
     Nat.add (Nat.mul (evalCode P a).1 (evalCode P b).2) (Nat.mul (evalCode P a).2 (evalCode P b).1))

def enc (P : Params) (e : Expr) : Nat :=
  let v := evalCode P e
  let w := Nat.mul P.W P.slots
  Nat.land (Nat.sub (Nat.add v.1 (Nat.shiftLeft 1 w)) (Nat.land v.2 (mask w))) (mask w)

noncomputable def lower (P : Params) (Q : Net) (x : Nat) (g : Bool) (e : Expr) (K : Nat)
    (R : Lift) : Bool :=
  Nat.ble (extent 0 e) P.D && Nat.ble (extent 1 e) P.D && Nat.ble (extent 2 e) P.D &&
  bridge P Q x g (enc P e) e.bound K R

end N16.NetLink
