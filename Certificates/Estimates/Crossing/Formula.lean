module
public import Certificates.Estimates.Crossing.Features
/-! # The five three-point expressions for the marked quadrilateral -/
@[expose] public section
namespace N16.Estimates.Crossing
open N16.Triples
open N16.Separation (Expr)

def scale (k : ℕ) := 2000^(2*(10-k))

def value (S : Basis) (x y : Arg) (w : Fr) :=
  Fr.total (S.map fun m => (m.eval x y w).div (scale m.k))

noncomputable def terms (S : Basis) (r s : Radial) (x y : Arg) (w : Arg) :=
  ((adjust r s x y w.dot).add (adjust s r y x w.dot)).sub ((Fr.nat 2).mul (value S x y w.dot))

noncomputable def sf (x : Fr) :=
  let v := x.sub ((Fr.nat 13).div 20)
  v.add (((Fr.nat 25).div 16).mul v.sq)

noncomputable def df (x : Fr) :=
  ((Fr.nat 13).div 20).mul (x.sub ((Fr.nat 3).div 10))

noncomputable def pre (x : Arg) (l : Radial) (i j : Nat) (A B : Basis) :=
  (((l.lower.eval x.arg).sub (value A x x .one)).sub
    (value B x x .one)).sub (twiceZ z i j x.dot)

noncomputable def m : Fr := Fr.ratio (.num mu) (2^48)
noncomputable def sx (x : Arg) :=
  (((pre x rSA 0 0 bundleA bundleA).sub (m.mul (sf x.dot))).sub
    ((Fr.nat 2).mul (shSSSD.eval x.arg))).div 12
noncomputable def dx (x : Arg) :=
  (((pre x rDA 0 0 bundleA bundleA).add (m.mul (df x.dot))).sub
    ((Fr.nat 2).mul (shDSSD.eval x.arg))).div 12
noncomputable def xx (x : Arg) :=
  (((pre x rXA 0 1 bundleA bundleB).sub ((Fr.nat 2).mul (shXSXX.eval x.arg))).sub
    (shXDXX.eval x.arg)).div 11
noncomputable def yy (x : Arg) :=
  ((pre x rYB 1 1 bundleB bundleB).sub ((Fr.nat 4).mul (shYXXY.eval x.arg))).div 10

noncomputable def total (a b c d e f : Fr) (g : Nat × Nat) :=
  (Fr.total [a,b,c,d,e,f]).sub (Fr.ratio (.coeff g) (2^48))

def S := input .edge 0
def Dg := input .edge 1
def X := input .free 2
def Y := input .free 3

noncomputable def SSD :=
  let x := S .u
  let y := S .v
  let w := Dg .t
  total (shSSSD.eval .u) (shSSSD.eval .v) (shDSSD.eval .t)
    (terms bundleA rSA rSA x y w) (terms bundleA rSA rDA y w x) (terms bundleA rDA rSA w x y) cSSD

noncomputable def SXX :=
  let x := S .u
  let y := X .v
  let w := X .t
  total (sx x) (shXSXX.eval .v) (shXSXX.eval .t)
    (terms bundleA rSA rXA x y w) (terms bundleB rXB rXB y w x) (terms bundleA rXA rSA w x y) cSXX

noncomputable def DXX :=
  let x := Dg .u
  let y := X .v
  let w := X .t
  total (dx x) (shXDXX.eval .v) (shXDXX.eval .t)
    (terms bundleA rDA rXA x y w) (terms bundleB rXB rXB y w x) (terms bundleA rXA rDA w x y) cDXX

noncomputable def XXY :=
  let x := X .u
  let y := X .v
  let w := Y .t
  total (xx x) (xx y) (shYXXY.eval .t)
    (terms bundleA rXA rXA x y w) (terms bundleB rXB rYB y w x) (terms bundleB rYB rXB w x y) cXXY

noncomputable def YYY :=
  let x := Y .u
  let y := Y .v
  let w := Y .t
  total (yy x) (yy y) (yy w)
    (terms bundleB rYB rYB x y w) (terms bundleB rYB rYB y w x) (terms bundleB rYB rYB w x y) cYYY

end N16.Estimates.Crossing
