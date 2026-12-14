module
public import N16.Symmetry.Group
public import N16.Precision.Result
public import Certificates.Candidate
/-! # Conclusions for the candidate and the global problem -/
@[expose] public section
noncomputable section
namespace N16.Precision
open Analytic LData Local Cover Candidate

theorem branch :
    ∃ a b c : ℝ, close a b c ∧ Symmetry.HasGroup (tetra a b c) ∧
      Valid (tetra a b c) ∧ InBox near (tetra a b c) ∧
      endpoint < energy (tetra a b c) ∧ energy (tetra a b c) < ceiling ∧
      ∀ y, Valid y → InBox candidateWhole y →
        energy (tetra a b c) ≤ energy y ∧
        (energy y = energy (tetra a b c) ↔ Congruent y (tetra a b c)) := by
  obtain ⟨a,b,c,hp,hg,hx,lo,hi,comp⟩ := canonical
  refine ⟨a,b,c,hp,Symmetry.group hg,valid hx.1,hx.1.2,lo,hi,?_⟩
  intro y hy hb
  have le (h : energy y ≤ energy (tetra a b c)) :=
    comp y hy (tube Typed.outer_bound hy hb (h.trans hx.energy_le)) h
  refine ⟨?_,fun e => le e.le,congruent_energy⟩
  exact le_of_not_gt fun h => h.ne (congruent_energy (le h.le))

/-- info: 'N16.Precision.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms branch

end N16.Precision
