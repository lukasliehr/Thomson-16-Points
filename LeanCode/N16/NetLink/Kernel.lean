module
public import N16.Separation.Net.Kernel
public import CAP.Wsos.CertKernel

/-!
# Relating a control net to the input polynomial

Let x be the packed rounded control net. The nonnegative integer
remainder r satisfies A times the exact control value = A K x + r
at each node. A single signed evaluation checks the whole identity.
All three coordinates are centred on [-1,1].
-/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos
abbrev Net := Separation.Net.Params
abbrev Signed := Nat × Nat

structure Lift where
  A : Nat
  bits : Nat
  rem : Nat

def plus (x y : Signed) : Signed := (Nat.add x.1 y.1, Nat.add x.2 y.2)
def scale (s : Nat) (x : Signed) : Signed := (Nat.mul s x.1, Nat.mul s x.2)

noncomputable def accumulate (a : Nat → Signed) : Nat → Signed :=
  Nat.rec (0,0) (fun j z => plus z (a j))

noncomputable def fact : Nat → Nat :=
  Nat.rec 1 (fun i a => Nat.mul a (Nat.succ i))

noncomputable def bin (d i : Nat) : Nat :=
  Nat.div (fact d) (Nat.mul (fact i) (fact (Nat.sub d i)))

noncomputable def basis (d s i : Nat) (x : Signed) : Signed :=
  let v := Nat.shiftLeft 1 s
  let k := Nat.sub d i
  let z := Nat.mul (bin d i) (Nat.mul (Nat.pow (Nat.add 1 v) i) (Nat.pow (Nat.sub v 1) k))
  scale z (cond (Nat.beq (Nat.mod k 2) 0) x (x.2,x.1))

noncomputable def line (d s : Nat) (a : Nat → Signed) : Signed :=
  accumulate (fun i => basis d s i (a i)) (Nat.succ d)

def control (Q : Net) (K A r x : Nat) : Signed :=
  (Nat.add (Nat.mul (Nat.mul A K) x) r, Nat.mul (Nat.mul A K) Q.bias)

noncomputable def row (P : Params) (Q : Net) (K A b r x : Nat) : Signed :=
  line Q.d P.W fun i => control Q K A (slot b r i) (slot Q.w x i)

noncomputable def plane (P : Params) (Q : Net) (K A b r x : Nat) : Signed :=
  line Q.d (Nat.mul P.W P.k1) fun j => row P Q K A b (slot (Nat.mul b Q.size) r j)
    (slot (Nat.mul Q.w Q.size) x j)

noncomputable def cube (P : Params) (Q : Net) (x : Nat) (g : Bool) (K : Nat) (R : Lift) : Signed :=
  let t := Nat.mul Q.size Q.size
  let u := slot Q.bits x (cond g 1 0)
  line Q.d (Nat.mul P.W P.k2) fun k => plane P Q K R.A R.bits (slot (Nat.mul R.bits t) R.rem k)
    (slot (Nat.mul Q.w t) u k)

def bound (Q : Net) (N K : Nat) (R : Lift) : Nat :=
  let t := Nat.add (Nat.mul (Nat.mul R.A K) (Nat.add (Nat.shiftLeft 1 Q.w) Q.bias))
    (Nat.shiftLeft 1 R.bits)
  Nat.add (Nat.shiftLeft (Nat.mul R.A N) (Nat.mul 3 Q.d))
    (Nat.shiftLeft (Nat.mul Q.count t) (Nat.mul 6 Q.d))

def layout (P : Params) (Q : Net) : Bool :=
  Nat.beq P.D Q.d && Nat.beq P.k1 Q.size &&
    Nat.beq P.k2 (Nat.mul Q.size Q.size) && Nat.beq P.slots Q.count

noncomputable def bridge (P : Params) (Q : Net) (x : Nat) (g : Bool) (f N K : Nat)
    (R : Lift) : Bool :=
  let m := mask (Nat.mul P.W P.slots)
  let y := cube P Q x g K R
  layout P Q && Nat.blt 0 R.A && Nat.blt 0 P.W &&
    Nat.blt (bound Q N K R) (Nat.shiftLeft 1 (Nat.pred P.W)) &&
    Nat.beq (Nat.land y.1 m)
      (Nat.land (Nat.add y.2 (Nat.shiftLeft (Nat.mul R.A f) (Nat.mul 3 Q.d))) m)

end N16.NetLink
