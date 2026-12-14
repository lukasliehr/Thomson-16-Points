module
public import N16.Graph.Kernel
public import N16.Zonal.Tree

/-! # Check the domain of a zonal exclusion against its graph or slab -/
@[expose] public section
namespace N16.Zonal
open N16.Graph N16.Cover CAP.Wsos

def both (k i j r : Nat) : Bool :=
  !(Nat.beq r i) && !(Nat.beq r j) && edge k i r && edge k j r

noncomputable def common (k i j : Nat) : Nat :=
  sumN (fun r => cond (both k i j r) 1 0) 16

noncomputable def expected (k i j : Nat) : Nat :=
  cond (edge k i j) (cond (Nat.beq (common k i j) 0) 1 0) (Nat.add 2 (common k i j))

noncomputable def graphFits (k B : Nat) : Bool :=
  every (fun j => every (fun i => Nat.blt (tag B i j) 9 && Nat.beq (tag B i j) (expected k i j)) j) 16

def markBox (W k i j : Nat) : Bool :=
  cond (edge k i j) (Nat.ble 13000 (low W i j)) (Nat.ble (high W i j) 13000)

noncomputable def slab (W k B : Nat) : Bool :=
  every (fun j => every (fun i => markBox W k i j && Nat.beq (edge k i j).toNat (edge k j i).toNat &&
    cond (Nat.beq (tag B i j) 9)
      (edge k i j && Nat.ble (high W i j) 14000)
      (cond (Nat.beq (tag B i j) 10) (Nat.ble 14000 (low W i j))
        (Nat.blt (tag B i j) 9 && Nat.beq (tag B i j) (expected k i j)))) j) 16

/-- All records retain both the graph number and the table-domain encoding. -/
def Proved (T : Nat → Table) (k : Nat) : Prop :=
  ∃ B, graphFits k B = true ∧ Closed T B full

def ProvedSlab (T : Nat → Table) (W : Nat) : Prop :=
  ∃ k B, slab W k B = true ∧ Closed T B full

end N16.Zonal
