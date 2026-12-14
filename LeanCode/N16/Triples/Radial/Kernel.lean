module
public import N16.Triples.Radial
public import N16.Separation.BigKernel

/-!
# A univariate checker for the stationary pair weights

Midpoint subdivision runs on integer endpoints in a common scale. On
each interval the homogeneous numerator is checked by one signed
Kronecker comparison. The only variable in the transformed polynomial
is nonnegative.
-/
@[expose] public section
namespace N16.Triples.Radial
open N16.Separation (Expr)

def project (p q : Expr) : Expr → Expr
  | .num c => .num c
  | .u => p
  | .v | .t => .num 0
  | .times f g => .times (project p q f) (project p q g)
  | .plus f g => .plus (.times (project p q f) (q.power (g.degree-f.degree)))
      (.times (project p q g) (q.power (f.degree-g.degree)))
  | .minus f g => .minus (.times (project p q f) (q.power (g.degree-f.degree)))
      (.times (project p q g) (q.power (f.degree-g.degree)))

def dyad (f : Expr) (a b n : Nat) : Bool :=
  let p := Expr.plus (.num a) (.times (.num b) .u)
  let q := Expr.times (.num n) (.plus (.num 1) .u)
  (project p q f).ge 4608 51

def check (f : Expr) : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, n => dyad f a b n
  | m+1, a, b, n =>
    dyad f a b n ||
      (check f m (2*a) (a+b) (2*n) && check f m (a+b) (2*b) (2*n))

def bound (f : Expr) : Bool :=
  check (project (.minus (.times (.num 2) .u) (.num 1)) (.num 1) f) 8 0 1 1 &&
  (project (.num 1) (.num 1) f).ge 512 51

def first : Zone → Nat
  | .far => 1300959702473
  | .edge => 761764001128
  | .tight => 827195269511
  | .free => 761764001128

def last : Zone → Nat
  | .far | .free => 2199023255553
  | .edge | .tight => 1300959702474

def inspect (z : Zone) (f : Fr) : Bool := check f.num 8 (first z) (last z) (2^40)

def horner (x : Fr) : Digits → Fr
  | [] => .zero
  | [c] => .integral (.coeff c)
  | c :: b :: xs => (Fr.integral (.coeff c)).add (x.mul (horner x (b::xs)))

def chord : Fr := .integral .u
def dot : Fr := Fr.one.sub (chord.sq.div 2)
def coordinate (z : Zone) : Fr :=
  (((Fr.nat 2000).mul dot).sub (.integral (.coeff z.mid))).div z.rad

def termPoly (r : Radial) (z : Zone) : Fr :=
  (horner (coordinate z) r.terms).div (2^48)

def seriesPoly (p : Series) (z : Zone) : Fr :=
  (horner (coordinate z) p.cs).div p.d.succ

def lowPoly (r s : Radial) (z : Zone) : Fr :=
  (Fr.one.add (((Fr.one.add dot).div 2).mul ((r.termPoly z).add (s.termPoly z)))).sub
    (chord.mul (seriesPoly r.lower z))

def upperSlope (r : Radial) (z : Zone) : Fr :=
  ((chord.sq.mul chord).mul
    ((seriesPoly r.slope z).add ((Fr.nat r.error).div (2^48)))).sub Fr.one

def lowerSlope (r : Radial) (z : Zone) : Fr :=
  Fr.one.sub ((chord.sq.mul chord).mul
    ((seriesPoly r.slope z).sub ((Fr.nat r.error).div (2^48))))

def test (r s : Radial) (z : Zone) : Bool :=
  inspect z (r.lowPoly s z) &&
  (Nat.beq r.error 0 || (inspect z (r.upperSlope z) && inspect z (r.lowerSlope z))) &&
  bound (.plus (.num r.limit) (.horner .u r.terms)) &&
  bound (.minus (.num r.limit) (.horner .u r.terms))

end N16.Triples.Radial
