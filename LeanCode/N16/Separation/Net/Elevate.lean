module
public import N16.Separation.Net.Kernel
public import CAP.UniPos.Kernel

/-!
# Comparing Bernstein nets of different degrees

The low-degree control net is multiplied in homogeneous coordinates
by one binomial power for each variable. The common bias is unchanged.
-/
@[expose] public section
namespace N16.Separation.Net
open CAP

namespace Elevate

noncomputable def fact : Nat → Nat :=
  Nat.rec 1 (fun i v => Nat.mul v (Nat.succ i))

noncomputable def bin (n i : Nat) : Nat :=
  Nat.div (fact n) (Nat.mul (fact i) (fact (Nat.sub n i)))

noncomputable def line (d step : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i v =>
    Nat.add v (Nat.shiftLeft (Nat.mul (bin d i) (f i)) (Nat.mul step i))) (Nat.succ d)

noncomputable def plane (Q : Params) (w r x : Nat) : Nat :=
  line Q.d (Nat.mul w r) fun j =>
    line Q.d w (fun i => slot Q.w (slot (Nat.mul Q.w Q.size) x j) i)

noncomputable def array (Q : Params) (w r x : Nat) (g : Bool) : Nat :=
  let v := slot Q.bits x (cond g 1 0)
  line Q.d (Nat.mul (Nat.mul w r) r) fun k =>
    plane Q w r (slot (Nat.mul (Nat.mul Q.w Q.size) Q.size) v k)

def power (step n : Nat) : Nat :=
  Nat.pow (Nat.add 1 (Nat.shiftLeft 1 step)) n

def factor (w r n : Nat) : Nat :=
  Nat.mul (power w n) (Nat.mul (power (Nat.mul w r) n) (power (Nat.mul (Nat.mul w r) r) n))

def width (P Q : Params) : Nat :=
  Nat.add (Nat.add (Nat.max P.w Q.w) (Nat.mul 3 P.d)) 2

noncomputable def leAt (P Q : Params) (x y : Nat) (g : Bool) : Bool :=
  let w := width P Q
  let A := array P w P.size x g
  let B := Nat.mul (array Q w P.size y g) (factor w P.size (Nat.sub P.d Q.d))
  Nat.blt (Nat.sub A B) (Nat.shiftLeft 1 (Nat.mul w P.count)) &&
    CAP.UniPos.geTest w P.count A B

noncomputable def le (P Q : Params) (x y : Nat) : Bool :=
  Nat.ble Q.d P.d && Nat.beq P.b Q.b &&
  leAt P Q x y false && leAt P Q x y true

end Elevate
end N16.Separation.Net
