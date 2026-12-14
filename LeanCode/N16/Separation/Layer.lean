module

public import N16.Separation.FastBox

/-!
# Immediate checks on a parameterized certificate

Use the row index bounds once. Evaluate coefficient masses by the same
positive and negative arithmetic as at the Kronecker point, with all
three arguments set to 1.
-/

@[expose] public section

namespace N16.Separation.Fast

def mass (z : Signed) := Nat.add z.1 z.2

def nodeAt (w a : Nat) (d : PairData) (s : Span) (ls : List Slice) : Bool :=
  let r := (Expr.residual d).substT a
  let z := diff (mul (s.scale,0) (r.pack w)) (total w a s ls)
  Nat.blt (Nat.add (Nat.mul s.scale r.bound) (mass (total 0 a s ls))) (1 <<< (w-1)) &&
    Nat.beq z.1 z.2

def agrees (w n : Nat) (d : PairData) (s : Span) (ls : List Slice) : Bool :=
  Nat.ble 1 w && Nat.ble (Expr.residual d).degree 50 &&
    Nat.blt (Expr.residual d).tdeg n && Nat.blt ls.length n &&
    (List.range n).all fun j => nodeAt w j d s ls

def compare (w : Nat) (x y : Window) (rows : List Row) : Bool :=
  let p := (matrix w x y rows).1
  let n := Nat.add 1 (matrix w x y rows).2
  Nat.ble 1 w && Nat.blt (Nat.add (mass (matrix 0 x y rows)) 1) (1 <<< (w-1)) &&
    Nat.blt (Nat.sub p n) (1 <<< (w*1301)) && CAP.UniPos.geTest w 1301 p n

def check (rows : List Row) : Tree → Window → Window → Bool
  | .leaf w, x, y => compare w x y rows
  | .cut true l r, x, y => check rows l x.left y && check rows r x.right y
  | .cut false l r, x, y => check rows l x y.left && check rows r x y.right

def shape (s : Slice) : Bool :=
  s.rows.all fun a => Nat.ble a.y 25 && a.terms.all fun b => Nat.ble b.1 25

def positive (x y : Window) (s : Slice) : Bool :=
  shape s && check s.rows s.tree x y

end N16.Separation.Fast
