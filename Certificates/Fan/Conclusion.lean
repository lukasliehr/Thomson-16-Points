module
public import N16.Graph.Fan.Census
public import Certificates.Reduction
public import Certificates.Graph.Tail.Library

/-! # Exact obligations of the five root classes -/
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

structure Census : Prop where
  root0 : Complete 0 R0.layers
  root1 : Complete 1 R1.layers
  root2 : Complete 2 R2.layers
  root3 : Complete 3 R3.layers
  root5 : Complete 5 R5.layers

theorem enumeration (h : Census) : Enumerates extended := by
  apply enumerates_of_matrices
  intro X hx
  have ctx {r : ℕ} (hr : r ≤ 5) (ha : Avoids X (LinkTable.earlier r)) :
      Context X r extended Tail.blockers Tail.complete :=
    ⟨hx,hr,ha,Tail.blockers_valid hx hx.noFour,Tail.complete_valid hx hx.noFour,_,hx.matrix.1⟩
  rcases hx.frontier with hx|hx|hx|hx|hx
  · exact finish_root (ctx (by decide)) h.root0 hx
  · exact finish_root (ctx (by decide)) h.root1 hx
  · exact finish_root (ctx (by decide)) h.root2 hx
  · exact finish_root (ctx (by decide)) h.root3 hx
  · exact finish_root (ctx (by decide)) h.root5 hx

theorem solution (h : Census) : Thomson16 := thomson16_of_enumeration (enumeration h)

/-- info: 'N16.Graph.Fan.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms solution
end N16.Graph.Fan
