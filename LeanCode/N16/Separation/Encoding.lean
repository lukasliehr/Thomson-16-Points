module

/-!
# Integer encoding for the separation identity

The coefficients of the polynomial and each circular feature are integers
after a single common rescaling. Evaluate the difference of the two sides at
the Kronecker point, keeping the positive and negative contributions apart.
`Identity.lean` proves that acceptance implies the identity over the reals.
-/

@[expose] public section

namespace N16.Separation

/-- An arithmetic expression with three variables and natural constants. -/
inductive Expr where
  | num : Nat → Expr
  | u | v | t
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Expr → Expr

namespace Expr

def degree : Expr → Nat
  | num _ => 0
  | u | v | t => 1
  | plus a b | minus a b => max a.degree b.degree
  | times a b => a.degree + b.degree

def bound : Expr → Nat
  | num c => c
  | u | v | t => 1
  | plus a b | minus a b => Nat.add a.bound b.bound
  | times a b => Nat.mul a.bound b.bound

/-- Positive and negative contributions at the Kronecker point. -/
def code : Expr → Nat × Nat
  | num c => (c, 0)
  | u => (1 <<< 96, 0)
  | v => (1 <<< (96 * 33), 0)
  | t => (1 <<< (96 * 1089), 0)
  | plus a b => (Nat.add a.code.1 b.code.1, Nat.add a.code.2 b.code.2)
  | minus a b => (Nat.add a.code.1 b.code.2, Nat.add a.code.2 b.code.1)
  | times a b =>
    (Nat.add (Nat.mul a.code.1 b.code.1) (Nat.mul a.code.2 b.code.2),
     Nat.add (Nat.mul a.code.1 b.code.2) (Nat.mul a.code.2 b.code.1))

def check (f : Expr) : Bool :=
  Nat.ble f.degree 32 && Nat.blt f.bound (1 <<< 95) && Nat.beq f.code.1 f.code.2

def coeff (c : Nat × Nat) : Expr := minus (num c.1) (num c.2)

/-- Coefficients in ascending order, each stored as a difference. -/
def horner (x : Expr) : List (Nat × Nat) → Expr
  | [] => num 0
  | [c] => coeff c
  | c :: b :: l => plus (coeff c) (times x (horner x (b :: l)))

def A := minus t (times u v)

def W := times (minus (num 1) (times u u)) (minus (num 1) (times v v))

def circle : Nat → Expr × Expr
  | 0 => (num 1, A)
  | n+1 => ((circle n).2, minus (times (times (num 2) A) (circle n).2) (times W (circle n).1))

end Expr

structure Feature where
  weight : Nat
  radial : List (Nat × Nat)
  order : Nat

def Feature.form (g : Feature) : Expr :=
  (((Expr.num g.weight).times (Expr.horner .u g.radial)).times
    (Expr.horner .v g.radial)).times (Expr.circle g.order).1

def expansion : List Feature → Expr
  | [] => .num 0
  | g :: gs => .plus g.form (expansion gs)

def difference (h : List (Nat × Nat)) (c : Nat) (gs : List Feature) : Expr :=
  .minus (.minus (Expr.horner .t h) (.num c)) (expansion gs)

end N16.Separation
