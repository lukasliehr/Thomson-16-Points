module

public import N16.Separation.BoxKernel

/-!
# Fast evaluation of the packed box test

A coordinate substitution multiplies a packed number by a sparse
two-term factor. Use a shift and two scalar products for each such step.
-/

@[expose] public section

namespace N16.Separation.Fast

def step (s l h n : Nat) : Nat :=
  Nat.add (Nat.mul l n) (Nat.shiftLeft (Nat.mul h n) s)

def repeatLin (s l h k n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ z => step s l h z) k

def act (s : Nat) (r : Window) (k n : Nat) : Nat :=
  repeatLin s r.lo r.hi k (repeatLin s r.den r.den (25-k) n)

def row (s : Nat) (r : Window) : List (Nat × Signed) → Signed
  | [] => (0,0)
  | c :: cs =>
    (Nat.add (act s r c.1 c.2.1) (row s r cs).1,
     Nat.add (act s r c.1 c.2.2) (row s r cs).2)

def matrix (w : Nat) (x y : Window) : List Row → Signed
  | [] => (0,0)
  | c :: cs =>
    (Nat.add (act (51*w) y c.y (row w x c.terms).1) (matrix w x y cs).1,
     Nat.add (act (51*w) y c.y (row w x c.terms).2) (matrix w x y cs).2)

def leaf (w : Nat) (x y : Window) (rows : List Row) : Bool :=
  let p := (matrix w x y rows).1
  let n := Nat.add 1 (matrix w x y rows).2
  let e := Expr.minus (.matrix (.chart x .u) (.chart y .v) rows) (.num 1)
  Nat.ble 1 w && Nat.ble e.degree 50 && Nat.blt e.bound (1 <<< (w-1)) &&
  Nat.blt (Nat.sub p n) (1 <<< (w*1301)) && CAP.UniPos.geTest w 1301 p n

def tree (rows : List Row) : Tree → Window → Window → Bool
  | .leaf w, x, y => leaf w x y rows
  | .cut true l r, x, y => tree rows l x.left y && tree rows r x.right y
  | .cut false l r, x, y => tree rows l x y.left && tree rows r x y.right

def ok (x y : Window) (s : Slice) : Bool :=
  (s.rows.all fun a => Nat.ble a.y 25 && a.terms.all fun b => Nat.ble b.1 25) &&
    tree s.rows s.tree x y

end N16.Separation.Fast

namespace N16.Separation.Fast

def add (a b : Signed) : Signed :=
  (Nat.add a.1 b.1,Nat.add a.2 b.2)

def diff (a b : Signed) : Signed :=
  (Nat.add a.1 b.2,Nat.add a.2 b.1)

def mul (a b : Signed) : Signed :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2),Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))

def shift (w : Nat) (a : Signed) : Signed :=
  (Nat.shiftLeft a.1 w, Nat.shiftLeft a.2 w)

def col (w : Nat) : List (Nat × Signed) → Signed
  | [] => (0,0)
  | c :: cs => add (shift (w*c.1) c.2) (col w cs)

def grid (w : Nat) : List Row → Signed
  | [] => (0,0)
  | c :: cs => add (shift (w*51*c.y) (col w c.terms)) (grid w cs)

def total (w a : Nat) (s : Span) : List Slice → Signed
  | [] => (0,0)
  | c :: cs =>
    add (mul ((((Expr.upper s).power cs.length).substT a).pack w) (grid w c.rows))
      (mul (((Expr.lower s).substT a).pack w) (total w a s cs))

def matchAt (w a : Nat) (d : PairData) (s : Span) (ls : List Slice) : Bool :=
  let g := (Expr.fullCheck d s ls).substT a
  let z := diff (mul (s.scale,0) (((Expr.residual d).substT a).pack w)) (total w a s ls)
  Nat.ble 1 w && Nat.ble g.degree 50 && Nat.blt g.bound (1 <<< (w-1)) && Nat.beq z.1 z.2

def identity (w n : Nat) (d : PairData) (s : Span) (ls : List Slice) : Bool :=
  Nat.blt (Expr.fullCheck d s ls).tdeg n &&
    (List.range n).all fun j => matchAt w j d s ls

end N16.Separation.Fast
