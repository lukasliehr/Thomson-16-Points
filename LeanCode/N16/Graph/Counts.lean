module

public import N16.Graph.Finite

/-!
# Numerical filters as finite statements about a Boolean contact matrix

The degree sum counts each edge twice. Every triangle occurs six times
in the ordered sum below. The alternatives correspond to T = 2m - 56
and T = 2m - 55 respectively. These are conditions on the input of the
finite search and are not assumed as axioms.
-/

@[expose] public section

namespace N16.Graph
open Finset

def degreeSum (A : Adj) : ℕ := ∑ i, deg A i

def degreeFour (A : Adj) : ℕ := (univ.filter fun i => deg A i = 4).card

def orderedTriangles (A : Adj) : ℕ :=
  ∑ i, ∑ j, ∑ k, if A i j && A i k && A j k then 1 else 0

def Aggregate (A : Adj) : Prop :=
  let twice := degreeSum A
  let four := degreeFour A
  let tri := orderedTriangles A
  72 ≤ twice ∧ twice ≤ 84 ∧
  ((tri + 6*56 = 6*twice ∧ four ≤ 9 ∧
    (74 ≤ twice → four ≤ 8) ∧ (76 ≤ twice → four ≤ 7) ∧
    (80 ≤ twice → four ≤ 6) ∧ (82 ≤ twice → four ≤ 5) ∧ (84 ≤ twice → four ≤ 4)) ∨
   (tri + 6*55 = 6*twice ∧ 74 ≤ twice ∧ twice ≤ 80 ∧ four ≤ 6 ∧
    (78 ≤ twice → four ≤ 5) ∧ (80 ≤ twice → four ≤ 4)))

/-- The suffix condition can be formulated entirely over finite graphs.
Neither connectivity nor an embedding in a surface is required. -/
structure Eligible (A : Adj) (stars bad : List Patch) : Prop where
  diag : ∀ i, A i i = false
  comm : ∀ i j, A i j = A j i
  degrees : ∀ i, 4 ≤ deg A i ∧ deg A i ≤ 6
  counts : Aggregate A
  neighborhoods : ∀ v, ∃ P ∈ stars, Matches A v P
  excluded : Free A bad
  special : Free A [clique4,book]

theorem eligible_of_inputs {X : Family} {stars bad : List Patch}
    (hx : Restrictions X) (counts : Aggregate (contacts X))
    (links : ∀ v, Reaches X v stars) (avoid : Avoids X bad) :
    Eligible (contacts X) stars bad := by
  refine ⟨?_,?_,?_,counts,?_,free_iff.mpr avoid,free_iff.mpr (avoid_special hx.unit hx.cap hx.clique)⟩
  · intro i
    simp [contacts]
  · intro i j
    apply Bool.eq_iff_iff.mpr
    rw [contacts_iff,contacts_iff,real_inner_comm (X i) (X j),ne_comm]
  · intro i
    rw [deg_eq]
    exact ⟨hx.lower i,hx.upper i⟩
  · intro i
    obtain ⟨P,hP,p,hv,hp⟩ := links i
    exact ⟨P,hP,matches_iff.mpr ⟨p,hv,hp⟩⟩

end N16.Graph
