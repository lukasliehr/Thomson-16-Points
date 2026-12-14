module
public import Certificates.Localization
public import Certificates.Estimates.Counts
public import Certificates.Patches.Prefix11.All
public import Certificates.Patches.Final.All
public import Certificates.Graph.Five
public import N16.Crossing.NoFour

/-!
# Reduction to finite completion of the contact matrix

No numerical or continuous hypothesis remains in the completion statement.
The final premise ranges over Boolean adjacency matrices and finite
embeddings. All tests concerning actual configurations are applied here.
-/
@[expose] public section
namespace N16
open Graph

/-- All edge and triangle count filters hold for every minimizer. -/
theorem Minimum.aggregate {x : Family} (hx : Minimum x) : Aggregate (contacts x) :=
  hx.counts hx.noFour

theorem Minimum.frontier {x : Family} (hx : Minimum x) : Five.Reached x := by
  obtain ⟨a,b,c,d,_,f,_⟩ := Prefix11.verified hx
  exact Five.coverage hx
    ⟨hx.1.1,fun i j ne => (hx.cap i j ne).le,hx.noFour,
      fun i => (hx.degrees i).1,fun i => (hx.degrees i).2⟩
    hx.aggregate ⟨a,b,c,d,f⟩

theorem Minimum.matrix {x : Family} (hx : Minimum x) :
    Eligible (contacts x) links Blockers.all ∧ Five.MatrixFrontier (contacts x) := by
  have cap : SharpCap x := fun i j ne => (hx.cap i j ne).le
  have hr : Restrictions x :=
    ⟨hx.1.1,cap,hx.noFour,fun i => (hx.degrees i).1,fun i => (hx.degrees i).2⟩
  have hs : ∀ v, Reaches x v links := fun v =>
    links_census hr.unit cap hr.clique hx.avoidsCones v (hr.lower v) (hr.upper v)
  exact ⟨eligible_of_inputs hr hx.aggregate hs (Blockers.avoided hx),Five.matrix_frontier hx.frontier⟩

/-- The outstanding finite combinatorial check. -/
def Completion : Prop := Five.LastFive Blockers.all

theorem enumeration_of_completion (h : Completion) : Enumerates extended := by
  apply enumerates_of_matrices
  exact fun _ hx => h _ hx.matrix.1 hx.matrix.2

theorem thomson16_of_completion (h : Completion) : Thomson16 :=
  thomson16_of_enumeration (enumeration_of_completion h)

/-- info: 'N16.Minimum.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.matrix
/-- info: 'N16.thomson16_of_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson16_of_completion
end N16
