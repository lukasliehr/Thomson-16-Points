module
public import N16.Graph.Counts

/-!
# The boundary between label growth and parallel completion

Each vertex outside the patch has one of the recorded projections on
its labels. The projection of distinct vertices may coincide. No entry
of the list is required to occur in an actual completion.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ N16.Cover CAP

def Present (A : Adj) (p : Equiv.Perm (Fin 16)) (P : Patch) (count masks : ℕ) : Prop :=
  (∀ i j : Fin 16, i.val < P.n → j.val < P.n → i ≠ j →
    adjG P.edges i j = A (p i) (p j)) ∧
  ∀ j : Fin 16, P.n ≤ j.val → ∃ k < count, ∀ i : Fin 16, i.val < P.n →
    tbit (slot 16 masks k) i = A (p i) (p j)

end N16.Graph.Tail
