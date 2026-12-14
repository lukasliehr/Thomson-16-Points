module

public import N16.Separation.BigKernel

/-!
# Sparse bivariate slices and the subdivision checker

The marked pair product is expanded in Bernstein layers. Each layer
is a polynomial in the two chord lengths. A leaf checks positivity
after the substitutions (l + hX) / (d + dX) on its two intervals.
-/

@[expose] public section

namespace N16.Separation

/-- A nonnegative chord interval, represented as [lo/den, hi/den). -/
structure Window where
  lo : Nat
  hi : Nat
  den : Nat

def Window.left (s : Window) : Window := ⟨2*s.lo, s.lo+s.hi, 2*s.den⟩
def Window.right (s : Window) : Window := ⟨s.lo+s.hi, 2*s.hi, 2*s.den⟩

inductive Tree where
  | leaf : Nat → Tree
  | cut : Bool → Tree → Tree → Tree

structure Row where
  y : Nat
  terms : List (Nat × Signed)

structure Slice where
  rows : List Row
  tree : Tree

structure Span where
  l : Signed
  h : Signed
  den : Nat
  scale : Nat

namespace Expr

def plain (x : Expr) (k : Nat) := x.power k

def chart (R : Window) (x : Expr) (k : Nat) : Expr :=
  let n := plus (num R.lo) (times (num R.hi) x)
  let d := plus (num R.den) (times (num R.den) x)
  times (power n k) (power d (25-k))

def row (x : Nat → Expr) : List (Nat × Signed) → Expr
  | [] => num 0
  | c :: cs => plus (times (coeff c.2) (x c.1)) (row x cs)

def matrix (x y : Nat → Expr) : List Row → Expr
  | [] => num 0
  | a :: rest => plus (times (row x a.terms) (y a.y)) (matrix x y rest)

def lower (s : Span) := minus (times (num s.den) t) (coeff s.l)
def upper (s : Span) := minus (coeff s.h) (times (num s.den) t)

def assemble (s : Span) : List Slice → Expr
  | [] => num 0
  | l :: ls => plus (times (power (upper s) ls.length) (matrix (plain u) (plain v) l.rows))
      (times (lower s) (assemble s ls))

def fullCheck (p : PairData) (s : Span) (ls : List Slice) : Expr :=
  minus (times (num s.scale) (residual p)) (assemble s ls)

end Expr

def checkTree (rows : List Row) : Tree → Window → Window → Bool
  | .leaf w, x, y =>
    Expr.ge w 1301 (.minus (.matrix (.chart x .u) (.chart y .v) rows) (.num 1))
  | .cut true l r, x, y => checkTree rows l x.left y && checkTree rows r x.right y
  | .cut false l r, x, y => checkTree rows l x y.left && checkTree rows r x y.right

def Slice.ok (x y : Window) (s : Slice) : Bool :=
  (s.rows.all fun a => Nat.ble a.y 25 && a.terms.all fun b => Nat.ble b.1 25) &&
    checkTree s.rows s.tree x y

end N16.Separation
