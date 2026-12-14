module
public import N16.Graph.LinkTable.Kernel

/-!
# Checking all ordered projections of a complete link

The map f contains the vertices of the current prefix in their chosen
order. Unused vertices contribute attachment masks. A known vertex
can be marked closed only when it has no unused neighbour.
-/
@[expose] public section
namespace N16.Graph.LinkTable
open CAP CAP.Wsos N11.Circ

noncomputable def bits (b : Nat → Bool) : Nat → Nat :=
  Nat.rec 0 fun i r => Nat.add r (cond (b i) (Nat.shiftLeft 1 i) 0)

def leafEdge (g i j : Nat) : Bool := adjG g i.succ j.succ

noncomputable def attachment (g : Nat) (f : Nat → Nat) (d v : Nat) : Nat :=
  bits (fun i => leafEdge g (f i) v) d

noncomputable def induced (g : Nat) (f : Nat → Nat) : Nat → Nat :=
  Nat.rec 0 fun j r => Nat.add r (Nat.shiftLeft (attachment g f j (f j)) (pairs j))

noncomputable def unused (f : Nat → Nat) (d v : Nat) : Bool :=
  allN (fun i => !(Nat.beq (f i) v)) d

noncomputable def closable (g : Nat) (f : Nat → Nat) (D d : Nat) : Nat :=
  bits (fun i => allN (fun v => !(unused f d v) || !(leafEdge g (f i) v)) D) d

noncomputable def required (g : Nat) (f : Nat → Nat) (d : Nat) : Nat → Nat :=
  Nat.rec 0 fun v r => Nat.lor r
    (cond (unused f d v) (Nat.shiftLeft 1 (attachment g f d v)) 0)

noncomputable def validRow (D cost : Nat) (rankEq : Bool) (d need row : Nat) : Bool :=
  tbit (degrees row) D &&
  Nat.ble (lower row) cost && Nat.ble cost (upper row) &&
  (!(Nat.beq d D) || sameB (tied row) rankEq) &&
  Nat.beq (Nat.land need (next row)) need

noncomputable def inspect (T : Table) (D g cost : Nat) (rankEq : Bool)
    (d : Nat) (f : Nat → Nat) : Bool :=
  strict (induced g f d) fun G =>
  strict (closable g f D d) fun can =>
  strict (required g f d D) fun need =>
    allN (fun z =>
      !(Nat.beq (Nat.land can z) z) ||
        strict (lookup T d G z) (validRow D cost rankEq d need))
      (cond (Nat.beq d 6) 1 (Nat.shiftLeft 1 d))

def put (f : Nat → Nat) (d v : Nat) (i : Nat) : Nat := cond (Nat.beq i d) v (f i)

noncomputable def scan (T : Table) (D g cost : Nat) (rankEq : Bool) :
    Nat → Nat → (Nat → Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → (Nat → Nat) → Bool)
    (inspect T D g cost rankEq)
    (fun _ ih d f => inspect T D g cost rankEq d f &&
      allN (fun v => !(unused f d v) || ih d.succ (put f d v)) D)

noncomputable def verify (T : Table) (D g cost : Nat) (rankEq : Bool) :=
  scan T D g cost rankEq D 0 (fun _ => 0)

end N16.Graph.LinkTable
