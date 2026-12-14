module
public import N16.Graph.Tail.Present

/-! # Incremental data handed to the final two-label checker -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP Finset

def edges (P : Patch) : ℕ :=
  ∑ j ∈ range P.n, ∑ i ∈ range j, if adjG P.edges i j then 1 else 0

def triangles (P : Patch) : ℕ :=
  ∑ k ∈ range P.n, ∑ j ∈ range k, ∑ i ∈ range j,
    if adjG P.edges i j && adjG P.edges i k && adjG P.edges j k then 1 else 0

/-- Adjacency rows start at the low end, followed by the two counts.
No conditions are imposed on the unused high bits. -/
def Stats (P : Patch) (R M T : ℕ) : Prop :=
  (∀ i j : ℕ, i < P.n → j < P.n →
    tbit (slot 16 R i) j = ((i != j) && adjG P.edges i j)) ∧
  M = edges P ∧ T = triangles P

end N16.Graph.Tail

