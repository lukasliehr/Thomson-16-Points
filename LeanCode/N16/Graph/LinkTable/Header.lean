module
public import N16.Graph.LinkTable.Kernel
public import N16.Graph.TriangleBudget
public import Certificates.Graph.Stars

/-! # The hypotheses and consequences of a link-table query -/
@[expose] public section
namespace N16.Graph.LinkTable
open N11.Circ

def priority : List Patch :=
  [⟨5,863,1⟩,⟨5,859,1⟩,⟨5,591,1⟩,⟨5,843,1⟩,⟨5,587,1⟩,⟨6,25951,1⟩]

def earlier (r : Nat) := priority.take r

def root (r : Nat) : Patch := priority.getD r ⟨0,0,0⟩

structure Partial (X : Family) (v : Fin 16) (d G Z : ℕ) (B : ℕ → Fin 16) : Prop where
  inj : InjOn' B d
  mem : ∀ i < d, B i ∈ neighbors X v
  graph_lt : G < 2 ^ pairs d
  closed_lt : Z < 2 ^ d
  adj : ∀ i j, i < j → j < d → adjG G i j = contacts X (B i) (B j)
  closed : ∀ i < d, tbit Z i = true → ∀ y ∈ neighbors X v,
    contacts X (B i) y = true → ∃ j < d, B j = y

noncomputable def cost (X : Family) (v : Fin 16) :=
  3 * Graph.degree X v - incident (contacts X) v / 2

structure Result (X : Family) (v : Fin 16) (d : ℕ) (B : ℕ → Fin 16) (row : ℕ) : Prop where
  degree : tbit (degrees row) (Graph.degree X v) = true
  lo : lower row ≤ cost X v
  hi : cost X v ≤ upper row
  attach : ∀ y ∈ neighbors X v, (∀ j < d, B j ≠ y) →
    ∀ m < 2^d, (∀ i < d, tbit m i = contacts X (B i) y) → tbit (next row) m = true

end N16.Graph.LinkTable
