module
public import N16.Graph.Propagate.Budget

/-! # Soundness of one local propagation step -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record}

theorem Inputs.valid (a : Inputs x p P r rec) (best : Best x (LinkTable.root r) (p 0)) :
    Fan.valid r P rec = true := by
  simp only [Fan.valid,Bool.and_eq_true]
  exact ⟨⟨⟨(allN_iff _ _).mpr (fun i hi => Nat.blt_eq.mpr (a.pos_degree hi)),
    a.budget_ok⟩,a.viable_ok⟩,a.secondary_ok best⟩

theorem Accurate.refined (h : Accurate P rec) (r : ℕ) :
    Accurate (Fan.refined r P rec) rec := ⟨h.clean,h.matrix,h.edges,h.triangles⟩

theorem propagate (hx : Minimum x) (hr : r ≤ 5) (avoid : Avoids x (LinkTable.earlier r))
    (best : Best x (LinkTable.root r) (p 0)) (h : Fits x p P) (ha : Accurate P rec)
    (pad : ∀ i < P.n, slot 16 rec.rows i < 2 ^ P.n) (hn : P.n ≤ 14) :
    valid r P rec = true ∧ Fits x p (refined r P rec) ∧
    ∀ y, ¬Labelled p P.n y → ∀ i < P.n, tbit (mandatory r P rec) i = true →
      tbit (maskOf x p P.n y) i = true := by
  have a : Inputs x p P r rec := ⟨hx,hr,avoid,h,ha,pad,hn⟩
  exact ⟨a.valid best,a.refine_patch,fun y hy i hi he => a.requires hy hi he⟩

/-- info: 'N16.Graph.Fan.propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms propagate

end N16.Graph.Fan
