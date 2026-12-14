module

public import CAP.Wsos.CertKernel

/-!
# Packed zonal contributions on class labels

Entries of a factor and its Gram matrix are unscaled signed integers.
The block at index 0 is for degree 1. The factor denominator is external.
-/

@[expose] public section

namespace N16.Legendre

open CAP CAP.Wsos

structure Block where
  cols : List Nat
  gram : Nat

structure Blocks where
  q : Nat
  rb : Nat
  wG : Nat
  blocks : List Block

def Blocks.params (z : Blocks) : CAP.Wsos.Params :=
  ⟨0,0,0,0,0,0,0,z.q,z.rb,z.wG,0,0,0,0,0⟩

def Blocks.atIndex (z : Blocks) (k : Nat) : Block :=
  z.blocks.getD k ⟨[],0⟩

noncomputable def ok (z : Blocks) (q : Nat) : Bool :=
  Nat.beq z.q q && Nat.beq (z.blocks.length) 12 &&
    allN (fun k => gramOk z.params 0 (z.atIndex k).cols (z.atIndex k).gram) 12

def digit (z : Blocks) (a b k : Nat) : Nat :=
  slot z.wG (z.atIndex k).gram (Nat.add a (Nat.mul z.q b))

def bias (z : Blocks) : Nat := Nat.shiftLeft 1 (Nat.pred z.wG)

/-- Coefficient j of 8192 times the Legendre expansion, routing by sign. -/
def coeff (p n : Nat → Nat) : Nat → Nat
  | 0 => Nat.add (Nat.mul 4096 (n 1)) (Nat.add (Nat.mul 3072 (p 3)) (Nat.add (Nat.mul 2560 (n 5)) (Nat.add (Nat.mul 2240 (p 7)) (Nat.add (Nat.mul 2016 (n 9)) (Nat.mul 1848 (p 11))))))
  | 1 => Nat.add (Nat.mul 8192 (p 0)) (Nat.add (Nat.mul 12288 (n 2)) (Nat.add (Nat.mul 15360 (p 4)) (Nat.add (Nat.mul 17920 (n 6)) (Nat.add (Nat.mul 20160 (p 8)) (Nat.mul 22176 (n 10))))))
  | 2 => Nat.add (Nat.mul 12288 (p 1)) (Nat.add (Nat.mul 30720 (n 3)) (Nat.add (Nat.mul 53760 (p 5)) (Nat.add (Nat.mul 80640 (n 7)) (Nat.add (Nat.mul 110880 (p 9)) (Nat.mul 144144 (n 11))))))
  | 3 => Nat.add (Nat.mul 20480 (p 2)) (Nat.add (Nat.mul 71680 (n 4)) (Nat.add (Nat.mul 161280 (p 6)) (Nat.add (Nat.mul 295680 (n 8)) (Nat.mul 480480 (p 10)))))
  | 4 => Nat.add (Nat.mul 35840 (p 3)) (Nat.add (Nat.mul 161280 (n 5)) (Nat.add (Nat.mul 443520 (p 7)) (Nat.add (Nat.mul 960960 (n 9)) (Nat.mul 1801800 (p 11)))))
  | 5 => Nat.add (Nat.mul 64512 (p 4)) (Nat.add (Nat.mul 354816 (n 6)) (Nat.add (Nat.mul 1153152 (p 8)) (Nat.mul 2882880 (n 10))))
  | 6 => Nat.add (Nat.mul 118272 (p 5)) (Nat.add (Nat.mul 768768 (n 7)) (Nat.add (Nat.mul 2882880 (p 9)) (Nat.mul 8168160 (n 11))))
  | 7 => Nat.add (Nat.mul 219648 (p 6)) (Nat.add (Nat.mul 1647360 (n 8)) (Nat.mul 7001280 (p 10)))
  | 8 => Nat.add (Nat.mul 411840 (p 7)) (Nat.add (Nat.mul 3500640 (n 9)) (Nat.mul 16628040 (p 11)))
  | 9 => Nat.add (Nat.mul 777920 (p 8)) (Nat.mul 7390240 (n 10))
  | 10 => Nat.add (Nat.mul 1478048 (p 9)) (Nat.mul 15519504 (n 11))
  | 11 => Nat.mul 2821728 (p 10)
  | 12 => Nat.mul 5408312 (p 11)
  | _ => 0

def pos (z : Blocks) (a b j : Nat) : Nat :=
  Nat.sub (coeff (digit z a b) (fun _ => bias z) j)
    (coeff (fun _ => bias z) (digit z a b) j)

def neg (z : Blocks) (a b j : Nat) : Nat :=
  Nat.sub (coeff (fun _ => bias z) (digit z a b) j)
    (coeff (digit z a b) (fun _ => bias z) j)

noncomputable def traceCost (z : Blocks) (q : Nat) (n : Nat → Nat) : Nat :=
  Nat.mul 4096 (sumN (fun a =>
    Nat.mul (n a) (sumN (fun k => Nat.sub (digit z a a k) (bias z)) 12)) q)

end N16.Legendre
