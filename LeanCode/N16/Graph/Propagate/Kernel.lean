module
public import N16.Graph.Fan.Positions
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-!
# One simultaneous propagation step

Each partial row yields a mask of allowed final degrees. Intersect
with the remaining capacity and with the old closed bit. A row is
closed if it cannot receive any more edges. All future labels must
contact it if its degree deficit equals the remaining number of labels.
-/
@[expose] public section
namespace N16.Graph.Fan
open CAP CAP.Wsos N11.Circ

noncomputable def qrow (r : Nat) (P : Patch) (R w : Nat) : Nat :=
  let s := slot 16 R w
  let ids := positions s
  let d := count s
  LinkTable.lookup (LinkTable.table r) d (induced R ids d) (gather P.closed ids d)

def remaining (P : Patch) := Nat.sub 16 P.n

noncomputable def dnow (rec : Record) (w : Nat) := count (slot 16 rec.rows w)

noncomputable def allowedDegree (r : Nat) (P : Patch) (rec : Record) (w : Nat) :=
  let d := dnow rec w
  Nat.land (LinkTable.degrees (qrow r P rec.rows w))
    (cond (tbit P.closed w) (pow d) (mask (Nat.succ (Nat.add d (remaining P)))))

def least (s : Nat) : Nat := cond (tbit s 4) 4 (cond (tbit s 5) 5 6)
def greatest (s : Nat) : Nat := cond (tbit s 6) 6 (cond (tbit s 5) 5 4)

noncomputable def lo (r : Nat) (P : Patch) (rec : Record) (w : Nat) :=
  least (allowedDegree r P rec w)

noncomputable def hi (r : Nat) (P : Patch) (rec : Record) (w : Nat) :=
  greatest (allowedDegree r P rec w)

noncomputable def fullRow (r : Nat) (P : Patch) (rec : Record) (w : Nat) : Bool :=
  Nat.beq (dnow rec w) (hi r P rec w)

noncomputable def allNeeded (r : Nat) (P : Patch) (rec : Record) (w : Nat) : Bool :=
  Nat.beq (Nat.add (dnow rec w) (remaining P)) (lo r P rec w)

noncomputable def forced (r : Nat) (P : Patch) (rec : Record) : Nat :=
  LinkTable.bits (fullRow r P rec) P.n

noncomputable def mandatory (r : Nat) (P : Patch) (rec : Record) : Nat :=
  LinkTable.bits (allNeeded r P rec) P.n

noncomputable def refined (r : Nat) (P : Patch) (rec : Record) : Patch :=
  {P with closed := forced r P rec}

noncomputable def weightSum (rec : Record) (w : Nat) (f : Nat → Nat) : Nat :=
  let s := slot 16 rec.rows w
  sumN (fun j => f (dig (positions s) j)) (count s)

noncomputable def fullCost (rec : Record) (w : Nat) : Nat :=
  let s := slot 16 rec.rows w
  let h := weightSum rec w fun j => count (Nat.land s (slot 16 rec.rows j))
  Nat.sub (Nat.mul 3 (count s)) (Nat.div h 2)

noncomputable def costLo (r : Nat) (P : Patch) (rec : Record) (w : Nat) :=
  cond (fullRow r P rec w) (fullCost rec w) (LinkTable.lower (qrow r P rec.rows w))

noncomputable def costHi (r : Nat) (P : Patch) (rec : Record) (w : Nat) :=
  cond (fullRow r P rec w) (fullCost rec w) (LinkTable.upper (qrow r P rec.rows w))

def floorDegree (r : Nat) : Nat := cond (Nat.beq r 5) 5 4

noncomputable def costMin (r : Nat) (P : Patch) (rec : Record) :=
  Nat.add (sumN (costLo r P rec) P.n) (Nat.mul (remaining P) (Nat.mul 2 (floorDegree r)))

noncomputable def costMax (r : Nat) (P : Patch) (rec : Record) :=
  Nat.add (sumN (costHi r P rec) P.n) (Nat.mul (remaining P) 14)

noncomputable def viable (r : Nat) (P : Patch) (rec : Record) :=
  let a := costMin r P rec
  let b := costMax r P rec
  (Nat.ble a 165 && Nat.ble 165 b) || (Nat.ble a 168 && Nat.ble 168 b)

noncomputable def budgetOk (r : Nat) (P : Patch) (rec : Record) : Bool :=
  let m := sumN (dnow rec) P.n
  let u := sumN (hi r P rec) P.n
  let s := remaining P
  Nat.ble m 84 &&
  Nat.ble 72 (Nat.add u (Nat.mul 6 s)) &&
  Nat.ble (Nat.add 72 m) (Nat.add (Nat.mul 2 u) (Nat.mul s (Nat.pred s))) &&
  Nat.ble (sumN (fun i => cond (Nat.beq (hi r P rec i) 4) 1 0) P.n) 9

noncomputable def tieOk (r : Nat) (P : Patch) (rec : Record) : Bool :=
  !(fullRow r P rec 0) ||
    allN (fun i =>
      !(fullRow r P rec i && LinkTable.tied (qrow r P rec.rows i)) ||
      Nat.ble (weightSum rec i (lo r P rec)) (weightSum rec 0 (hi r P rec))) P.n

noncomputable def valid (r : Nat) (P : Patch) (rec : Record) : Bool :=
  allN (fun i => Nat.blt 0 (allowedDegree r P rec i)) P.n &&
    budgetOk r P rec && viable r P rec && tieOk r P rec

end N16.Graph.Fan
