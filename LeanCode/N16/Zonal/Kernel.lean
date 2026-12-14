module

public import N16.Zonal.Bernstein
public import CAP.UniPos.Kernel
public import CAP.Wsos.CertKernel

/-! # Packed chord rows

A column has 384 slots of width 80. The 12 slots per segment give lower
estimates for coefficient ratios in units of 2⁻³⁶. Column zero carries a
bias, so the five Gram entries can be shifted to nonnegative coefficients.
-/
@[expose] public section
namespace N16.Zonal
open CAP CAP.Wsos

def D : Nat := 32000000000

structure Table where
  left : Nat
  step : Nat
  col : Nat → Nat

def endpoint (T : Table) (s : Nat) : Nat := Nat.add T.left (Nat.mul T.step s)

def row (T : Table) (d k : Nat) := slot 80 (T.col d) k

def entryOK (T : Table) (j k d : Nat) : Bool :=
  let v := row T d (Nat.add (Nat.mul 12 j) k)
  let a := endpoint T j
  let b := endpoint T (Nat.succ j)
  Nat.blt v (Nat.shiftLeft 1 (cond (Nat.beq d 0) 77 39)) &&
  Nat.ble (Nat.add (Nat.mul v (Nat.mul 128 (m1 D a b k))) (Nat.shiftLeft (neg D a b k d) 36))
    (Nat.shiftLeft (pos D a b k d) 36)

noncomputable def tableOK (T : Table) : Bool :=
  Nat.blt 0 T.step &&
  allN (fun d => Nat.blt (T.col d) (Nat.shiftLeft 1 (80*384))) 6 &&
  allN (fun j => allN (fun k => allN (fun d => entryOK T j k d) 6) 12) 32

/-- Compare an entire set of Bernstein rows by a single bit test. -/
noncomputable def boundOK (T : Table) (H : Nat → Nat) (m l u : Nat) : Bool :=
  let lhs := Nat.add (T.col 0) (sumN (fun d => Nat.mul (H d) (T.col (Nat.succ d))) 5)
  let rhs := Nat.add m (Nat.shiftLeft (sumN H 5) 38)
  Nat.blt l u && Nat.ble u 32 && Nat.blt m (Nat.shiftLeft 1 77) &&
  allN (fun d => Nat.blt (H d) (Nat.shiftLeft 1 35)) 5 &&
  UniPos.geTest 80 (Nat.mul 12 (Nat.sub u l))
    (Nat.land (Nat.shiftRight lhs (Nat.mul (80*12) l)) (mask (Nat.mul (80*12) (Nat.sub u l))))
    (Nat.mul rhs (ones 80 (Nat.mul 12 (Nat.sub u l))))

end N16.Zonal
