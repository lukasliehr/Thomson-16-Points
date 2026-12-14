module

public import N16.Separation.Encoding

/-!
# Data of a pair certificate

Each feature may have a scalar shift in the projection along the second
axis of the marked pair. Only even circular modes use a nonzero shift.
-/

@[expose] public section

namespace N16.Separation

abbrev Signed := Nat × Nat

def pad : List Signed → List Signed
  | [] => []
  | c :: cs => c :: (0,0) :: pad cs

structure Mode where
  weight : Nat
  coeff : List Signed
  radialOdd : Bool
  angle : Nat
  angleOdd : Bool
  shift : Signed

namespace Mode

def freq (g : Mode) : Nat := 2*g.angle + (if g.angleOdd then 1 else 0)

def feat (g : Mode) : Feature :=
  ⟨g.weight, if g.radialOdd then (0,0) :: pad g.coeff else pad g.coeff, g.freq⟩

def amp (g : Mode) : Signed := if g.angleOdd then (0,0) else g.shift

def rd (g : Mode) : Nat := g.coeff.length - 1

def exp (g : Mode) : Nat := 2 * g.rd + (if g.radialOdd then 1 else 0) + 2 * g.angle

end Mode

namespace Expr

def power (x : Expr) : Nat → Expr
  | 0 => num 1
  | n+1 => times (power x n) x

def rq (x w : Expr) : Nat → Expr × Expr
  | 0 => (num 1, x)
  | n+1 => ((rq x w n).2, minus (times (times (num 2) x) (rq x w n).2)
    (times w (rq x w n).1))

def hom (x p : Expr) : List Signed → Expr
  | [] => num 0
  | [c] => coeff c
  | c :: b :: cs => plus (times (coeff c) (power p (cs.length+1)))
    (times (times x x) (hom x p (b :: cs)))

def first := minus (minus (num 4) (times u u)) (times v v)
def second := minus (times v v) (times u u)
def leftSq := times (num 8) (plus (num 1) t)
def rightSq := times (num 8) (minus (num 1) t)

def radial (g : Mode) : Expr :=
  times (if g.radialOdd then first else num 1) (hom first leftSq g.coeff)

def azimuth (k : Nat) : Expr :=
  let w := times rightSq (minus leftSq (times first first))
  let a := minus (times (times (num 2) leftSq) (times second second)) w
  (rq a (times w w) k).1

def linear (g : Mode) : Expr :=
  if g.angleOdd then num 0 else
    times (times (times (num g.weight) (coeff g.amp)) (radial g)) (azimuth g.angle)

def cost (g : Mode) : Expr :=
  if g.angleOdd then num 0 else
    times (times (times (num g.weight) (power (coeff g.amp) 2)) (power leftSq g.exp))
      (power rightSq (2*g.angle))

def sumForms (f : Mode → Expr) : List Mode → Expr
  | [] => num 0
  | g :: gs => plus (f g) (sumForms f gs)

end Expr
end N16.Separation

namespace N16.Separation

/-- Shared denominator for force coefficients, harmonic shifts, the
target, and the supporting affine function. -/
def K : Nat := 1000000000 * 2^80

structure PairData where
  D : Nat
  h : List Signed
  h0 : Nat
  h1 : Nat
  modes : List Mode
  force : Signed
  tangent : Nat

namespace Expr

/-- Numerator of the affine lower bound 3w/2 - w³(1-t), w = a/2²⁴. -/
def support (a : Nat) : Expr :=
  times (num (1000000000*2^7)) (minus (num (3*a*2^48)) (times (num (2*a^3)) (minus (num 1) t)))

def constant (d : PairData) : Expr :=
  let anchor := times (num (2*d.D))
    (times (plus (num K) (times (coeff d.force) (plus (num 1) t))) (support d.tangent))
  let rest := times (num (2*K^2)) (minus (num (98*d.h0)) (num (7*d.h1)))
  let target := num (2*d.D*K*(92911655303*2^80))
  minus (minus (plus anchor rest) (sumForms cost d.modes)) target

def third (d : PairData) : Expr :=
  let a := minus (num 2) (power u 2)
  let b := minus (num 2) (power v 2)
  let potential := times (num (28*d.D*K^2))
    (plus (times (power u 2) (power v 3)) (times (power v 2) (power u 3)))
  let force := times (times (num (14*d.D*K)) (coeff d.force))
    (plus (times (minus b (times t a)) (power v 3))
      (times (minus a (times t b)) (power u 3)))
  plus potential force

def residual (d : PairData) : Expr :=
  plus (times (times (power u 3) (power v 3))
    (plus (constant d) (times (num (28*K)) (sumForms linear d.modes)))) (third d)

end Expr
end N16.Separation
