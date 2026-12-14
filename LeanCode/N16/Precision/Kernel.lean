module
public import N11.ParallelResearch1.Circ.UpperKernel
/-! # The residual force and energy of a rational tuple -/
@[expose] public section
namespace N16.Precision
open CAP CAP.Wsos N11.Circ

def lengthScale := 2^380
def forceScale := 2^200
def cubeScale := forceScale * lengthScale^3

def weight (r : Nat) := Nat.div cubeScale (Nat.pow (Nat.succ r) 3)
def price (r : Nat) := Nat.div (lengthScale^2) (Nat.succ r)

noncomputable def enough (p q : Pt) (r : Nat) : Bool :=
  pairOk 380 p q r &&
  Nat.ble (Nat.mul (2 * lengthScale^2) (wPos p q))
    (Nat.add (Nat.mul (2 * lengthScale^2) (wNeg p q))
      (Nat.mul (Nat.pow (Nat.succ r) 2) (Nat.mul p.d q.d))) &&
  Nat.ble cubeScale (Nat.mul (Nat.succ (weight r)) (Nat.pow r 3))

structure Data where
  pts : List Pt
  distances : List (List Nat)
  denominator : Nat
  factors : List Nat
  scalar : List Nat

namespace Data
noncomputable def point (D : Data) (i : Nat) := nthPt D.pts i
noncomputable def radius (D : Data) (i j : Nat) := rAt D.distances (min i j) (max i j)
noncomputable def w (D : Data) (i j : Nat) :=
  cond (Nat.beq i j) 0 (weight (D.radius i j))

def coord (p : Pt) (k : Nat) := cond (Nat.beq k 0) p.a (cond (Nat.beq k 1) p.b p.c)

noncomputable def pos (D : Data) (i k : Nat) :=
  Nat.mul (coord (D.point i) k) (nth D.factors i)

noncomputable def tests (D : Data) (i k : Nat) : Bool :=
  let p := Nat.add (sumN (fun j => Nat.mul (D.w i j) (D.pos j k)) 16)
    (Nat.mul (nth D.scalar i) D.denominator)
  let q := Nat.add (Nat.mul (sumN (D.w i) 16) D.denominator)
    (Nat.mul (nth D.scalar i) (D.pos i k))
  Nat.ble p (Nat.add q (Nat.mul 8 D.denominator)) &&
    Nat.ble q (Nat.add p (Nat.mul 8 D.denominator))

noncomputable def total (D : Data) :=
  sumN (fun i => sumN (fun j => cond (Nat.blt i j) (price (D.radius i j)) 0) 16) 16

noncomputable def check (D : Data) : Bool :=
  Nat.blt 0 D.denominator &&
  allN (fun i => unitOk (D.point i) &&
    Nat.beq (Nat.mul (D.point i).d (nth D.factors i)) D.denominator &&
    allN (D.tests i) 3) 16 &&
  allN (fun j => allN (fun i => enough (D.point i) (D.point j) (D.radius i j)) j) 16
end Data
end N16.Precision
