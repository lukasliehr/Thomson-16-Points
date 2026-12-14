module
public import N16.NetLink.Kernel
public import N16.Typed.Kernel

/-!
# Kernel checks for the degree-three star

The triple certificate needs only the physical Gram determinant. Both
the slack and the negative determinant are lowered onto one grid.
-/
@[expose] public section
namespace N16.Separation.Star3
open CAP CAP.Wsos N11.Circ

noncomputable def signOk (P : Params) (sP H : Nat) (I : Ival)
    (z : Legendre.Blocks) (a b : Nat) (S : Sign2) : Bool :=
  Nat.beq P.D 24 && Nat.beq S.pp.D 12 && penZero S.pen &&
  allN (Typed.link P H z a b S) 25 && signOk2 (Typed.signParams P S) sP S.Hp I S

noncomputable def signsOk (P : Params) (C : Cert) (Dm : Dom) (z : Legendre.Blocks)
    (sP : Nat) (sg : Nat → Nat → Sign2) : Bool :=
  all2N (fun a b => Nat.blt b a || Nat.beq (pcnt C a b) 0 ||
    signOk P sP (C.H a b) (Dm.iv a b) z a b (sg a b)) P.q

def domainWeight : Weight := ⟨[detGen], 0, 0, fun _ => 0, 0⟩

noncomputable def remainder (P : Params) (T : Ty) : Nat :=
  let p := Nat.shiftLeft 1 (Nat.mul P.W P.slots)
  residual2 P { T with weights := [] } p (Nat.sub p 1)

noncomputable def minusDet (P : Params) (T : Ty) : Nat :=
  let p := Nat.shiftLeft 1 (Nat.mul P.W P.slots)
  let m := Nat.sub p 1
  let u := aff p m T.bu (Nat.shiftLeft 1 P.W)
  let v := aff p m T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1))
  let t := aff p m T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2))
  subM p m 0 (genGo P p m u v t detGen.deg detGen.terms 0 0)

noncomputable def slackOk (P : Params) (T : Ty) (Q : Net.Params) (x K : Nat)
    (R : NetLink.Lift) : Bool :=
  flags P T && NetLink.bridge P Q x false (remainder P T) (bound2 P T 0 0) K R

noncomputable def detOk (P : Params) (T : Ty) (Q : Net.Params) (x K : Nat)
    (R : NetLink.Lift) : Bool :=
  Nat.ble 3 P.D && Nat.blt 0 K &&
    NetLink.bridge P Q x true (minusDet P T) (nGen P detGen) K R

end N16.Separation.Star3
