module

public import N16.Separation.Modal
public import CAP.UniPos.Kernel

/-!
# Wider Kronecker evaluations for the marked-pair inequalities

Only the low digits used by the bivariate expression need to be tested.
The checker also bounds the entire residual, including any higher bits.
-/

@[expose] public section

namespace N16.Separation.Expr

def pack (w : Nat) : Expr → Nat × Nat
  | num c => (c, 0)
  | u => (1 <<< w, 0)
  | v => (1 <<< (w * 51), 0)
  | t => (1 <<< (w * 2601), 0)
  | plus a b => (Nat.add (a.pack w).1 (b.pack w).1, Nat.add (a.pack w).2 (b.pack w).2)
  | minus a b => (Nat.add (a.pack w).1 (b.pack w).2, Nat.add (a.pack w).2 (b.pack w).1)
  | times a b =>
    (Nat.add (Nat.mul (a.pack w).1 (b.pack w).1) (Nat.mul (a.pack w).2 (b.pack w).2),
     Nat.add (Nat.mul (a.pack w).1 (b.pack w).2) (Nat.mul (a.pack w).2 (b.pack w).1))

def ge (w m : Nat) (f : Expr) : Bool :=
  let p := (pack w f).1
  let n := (pack w f).2
  Nat.ble 1 w && Nat.ble f.degree 50 && Nat.blt f.bound (1 <<< (w-1)) &&
  Nat.blt (Nat.sub p n) (1 <<< (w*m)) && CAP.UniPos.geTest w m p n

def substT (a : Nat) : Expr → Expr
  | num c => num c
  | u => u
  | v => v
  | t => num a
  | plus x y => plus (substT a x) (substT a y)
  | minus x y => minus (substT a x) (substT a y)
  | times x y => times (substT a x) (substT a y)

def tdeg : Expr → Nat
  | t => 1
  | num _ | u | v => 0
  | plus a b | minus a b => max a.tdeg b.tdeg
  | times a b => a.tdeg + b.tdeg

def zeroAt (w a : Nat) (f : Expr) : Bool :=
  let g := f.substT a
  Nat.ble 1 w && Nat.ble g.degree 50 && Nat.blt g.bound (1 <<< (w-1)) &&
  Nat.beq (g.pack w).1 (g.pack w).2

def identity (w n : Nat) (f : Expr) : Bool :=
  Nat.blt f.tdeg n && (List.range n).all fun i => f.zeroAt w i

end N16.Separation.Expr
