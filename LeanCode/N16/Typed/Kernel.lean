module
public import N11.ParallelResearch1.Circ.Kernel
public import N16.Legendre.Kernel

/-!
# Univariate checks for the typed witnesses with Legendre blocks

The three-point calculation uses the smaller polynomial H, of degree at
most six. Only the one-variable sign check needs the extra degrees.
The same power of two scales the two polynomials and the trace charge.
-/
@[expose] public section
namespace N16.Typed
open CAP CAP.Wsos N11.Circ

def padded (w d h j : Nat) : Nat :=
  cond (Nat.ble j d) (slot w h j) (Nat.shiftLeft 1 (Nat.pred w))

noncomputable def link (P : Params) (H : Nat) (z : Legendre.Blocks)
    (a b : Nat) (S : Sign2) (j : Nat) : Bool :=
  Nat.beq
    (Nat.add (Nat.add (padded S.pp.W (Nat.mul 2 S.pp.D) S.Hp j)
      (Nat.shiftLeft 1 (Nat.pred P.wP))) (Legendre.neg z a b j))
    (Nat.add (Nat.add (padded P.wP P.D H j) (Nat.shiftLeft 1 (Nat.pred S.pp.W)))
      (Legendre.pos z a b j))

def signParams (P : Params) (S : Sign2) : Params :=
  { P with D := Nat.mul 2 S.pp.D, wP := S.pp.W }

noncomputable def signOk (P : Params) (sP H : Nat) (I : Ival)
    (z : Legendre.Blocks) (a b : Nat) (S : Sign2) : Bool :=
  Nat.ble P.D 12 && Nat.ble 1 S.pp.D && Nat.ble S.pp.D 6 && penZero S.pen &&
  allN (link P H z a b S) 13 && signOk2 (signParams P S) sP S.Hp I S

noncomputable def signsOk (P : Params) (C : Cert) (Dm : Dom) (z : Legendre.Blocks)
    (sP : Nat) (sg : Nat → Nat → Sign2) : Bool :=
  all2N (fun a b => Nat.blt b a || Nat.beq (pcnt C a b) 0 ||
    signOk P sP (C.H a b) (Dm.iv a b) z a b (sg a b)) P.q

noncomputable def targetOk (z : Legendre.Blocks) (q : Nat) (n : Nat → Nat)
    (sP tp tq : Nat) : Bool :=
  Nat.beq tq (Nat.mul 1000000000 (Nat.shiftLeft 1 sP)) &&
  Nat.beq tp (Nat.add (Nat.mul 92911655303 (Nat.shiftLeft 1 sP))
    (Nat.mul 1000000000 (Legendre.traceCost z q n)))

end N16.Typed
