module
public import N16.Triples.Fraction
public import N16.Legendre.Gram

/-! # The polynomial forms used in crossing and count witnesses -/
@[expose] public section
namespace N16.Triples
open N16.Separation (Expr)
open N11.Circ
set_option maxHeartbeats 1500000

abbrev Digits := List (Nat × Nat)

structure Series where
  cs : Digits
  d : Nat

def Series.eval (p : Series) (u : Expr) : Fr :=
  Fr.ratio (Expr.horner u p.cs) p.d.succ

def signed (a : Nat × Nat) (d : Nat) : Fr := Fr.ratio (.coeff a) d.succ

/-- Input to a polynomial indexed by a pair type. The argument is the
centred box coordinate and dot is the actual inner product. -/
structure Arg where
  label : Nat
  arg : Expr
  dot : Fr

def input (s : Zone) (a : Nat) (x : Expr) : Arg :=
  ⟨a,x,.ratio (s.code x) 2000⟩

/-- Initial values and recurrence for the real circular zonal polynomials. -/
def waves (a b : Fr) : Nat → Fr × Fr
  | 0 => (.zero,.one)
  | 1 => (.one,a)
  | n+2 =>
    let p := waves a b (n+1)
    (p.2, ((((Fr.nat (cf (n+1))).mul a).mul p.2).sub (b.mul p.1)))

def wave (x y w : Fr) (k : Nat) : Fr :=
  (waves (w.sub (x.mul y)) ((Fr.one.sub x.sq).mul (Fr.one.sub y.sq)) k).2

structure Mode where
  k : Nat
  field : Nat → Digits

def Mode.eval (M : Mode) (x y : Arg) (w : Fr) : Fr :=
  let v := Expr.horner x.arg (M.field x.label)
  let u := Expr.horner y.arg (M.field y.label)
  (Fr.ratio (.times v u) (2^96)).mul (wave x.dot y.dot w M.k)

abbrev Basis := List Mode
def rooted (S : Basis) (x y : Arg) (w : Fr) := Fr.total (S.map fun M => M.eval x y w)

def twiceZ (z : Legendre.Blocks) (a b : Nat) (u : Fr) : Fr :=
  let rec horner : Nat → Fr
    | 0 => Fr.zero
    | n+1 =>
      let j := Nat.sub 12 n
      (Fr.integral (.coeff (Legendre.pos z a b j,Legendre.neg z a b j))).add (u.mul (horner n))
  (horner 13).div (2^108)

structure Radial where
  lower : Series
  slope : Series
  error : Nat
  terms : Digits
  limit : Nat

def Radial.multiplier (r : Radial) (x : Expr) := Fr.ratio (Expr.horner x r.terms) (2^48)

def adjust (r s : Radial) (x y : Arg) (w : Fr) : Fr :=
  let a := w.sub (x.dot.mul y.dot)
  let e := Fr.ratio (.num (Nat.mul r.limit s.error)) (2^96)
  ((a.mul (r.multiplier x.arg)).mul (s.slope.eval y.arg)).sub e

def atRoot (S : Basis) (r s : Radial) (x y : Arg) (w : Fr) : Fr :=
  ((adjust r s x y w).add (adjust s r y x w)).sub ((Fr.nat 2).mul (rooted S x y w))

def multiplier (cs : List Digits) (x : Expr) : Fr :=
  Fr.total (cs.map fun c => (Fr.ratio (.horner x c) (2^48)).sq)

structure Statistics where
  modes : Basis
  Z : Legendre.Blocks
  radial : Nat → Radial
  lower : Nat → List Digits
  upper : Nat → List Digits
  shared : Nat → List Digits
  C : Nat × Nat
  A : Nat × Nat
  B : Nat × Nat
  G : Nat × Nat
  D : Nat × Nat

namespace Statistics

def target (s : Statistics) (j : Nat) : Fr :=
  let a := signed s.A (Nat.pred (2^48))
  let b := signed s.B (Nat.pred (2^48))
  let g := signed s.G (Nat.pred (2^48))
  let d := signed s.D (Nat.pred (2^48))
  let c := signed s.C (Nat.pred (2^48))
  (((c.sub (d.div 560)).sub ((a.mul (.nat j)).div 14)).sub
    (b.mul (.nat (cond (Nat.beq j 3) 1 0)))).sub (g.mul (.nat (pairs j)))

def share (s : Statistics) (j : Nat) (x : Arg) : Fr :=
  let t := x.label
  let r := Fr.nat (Nat.sub j t)
  let low := r.sub ((Fr.nat (Nat.mul 2 (Nat.sub 4 t))).div 14)
  let high := ((Fr.nat (Nat.mul 2 (Nat.sub 6 t))).div 14).sub r
  let common := ((Fr.nat 2).div 14).sub (.nat (cond (Nat.beq (Nat.sub j t) 2) 1 0))
  let a := (s.radial t).lower.eval x.arg
  let b := (Fr.nat 2).mul (rooted s.modes x x Fr.one)
  let c := twiceZ s.Z 0 0 x.dot
  (((((a.sub b).sub c).div 14).sub (low.mul (multiplier (s.lower t) x.arg))).sub
    (high.mul (multiplier (s.upper t) x.arg))).sub (common.mul (multiplier (s.shared t) x.arg))

def root (s : Statistics) (a b : Arg) (c : Fr) : Fr :=
  atRoot s.modes (s.radial a.label) (s.radial b.label) a b c

def triple (s : Statistics) (j : Nat) (x y z : Arg) : Fr :=
  ((((((s.share j x).add (s.share j y)).add (s.share j z)).add
    (s.root x y z.dot)).add (s.root y z x.dot)).add (s.root z x y.dot)).sub (s.target j)

def residual (s : Statistics) (tight : Bool) (j : Nat) : Fr :=
  let f := fun i v => cond (Nat.ble i j) (input (cond tight .tight .edge) 1 v) (input .far 0 v)
  s.triple j (f 3 .u) (f 2 .v) (f 1 .t)

end Statistics
end N16.Triples
