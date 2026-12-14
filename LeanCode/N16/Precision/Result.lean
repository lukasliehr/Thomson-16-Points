module
public import N16.Precision.Anchors
public import N16.Candidate.Critical
/-! # The shape and energy with certified tolerances -/
@[expose] public section
noncomputable section
namespace N16.Precision
open Analytic LData Local

theorem canonical :
    ∃ a b c : ℝ, close a b c ∧ Precise (tetra a b c) ∧ Candidate.CellMin (tetra a b c) ∧
      endpoint < energy (tetra a b c) ∧ energy (tetra a b c) < ceiling ∧
      ∀ y, Valid y → InTube y → energy y ≤ energy (tetra a b c) →
        Congruent y (tetra a b c) := by
  obtain ⟨x,hx⟩ := Candidate.attained
  obtain ⟨Z,hZ,hN⟩ := hx.aligned
  have id := Orbit.identify_critical hN (hZ.critical hN)
  have he := hZ.2 Upper.competitor ⟨Upper.separation.unit,Candidate.incumbent⟩
  have hp := precise hN he
  rw [id] at hp
  refine ⟨Z 5 0,Z 5 1,Z 5 2,coordinates hp,hp,?_⟩
  rw [←id]
  have hv := Candidate.valid hZ.1
  have ht : InTube (toE Z) := ⟨Equiv.refl _,Candidate.small_error hZ.1 hZ.energy_le⟩
  exact ⟨hZ,lower hv ht,lt_of_le_of_lt he upper_price,
    fun _ hy ht le => hZ.comparison hN hy le ht⟩

theorem solution (h : Localization) :
    ∃ a b c : ℝ, close a b c ∧ Precise (tetra a b c) ∧ Minimum (tetra a b c) ∧
      (∀ y, Valid y → (energy y = energy (tetra a b c) ↔ Congruent y (tetra a b c))) ∧
      endpoint < energy (tetra a b c) ∧ energy (tetra a b c) < ceiling := by
  obtain ⟨a,b,c,hp,hg,hx,lo,hi,comp⟩ := canonical
  obtain ⟨x,hm⟩ := exists_global
  have hv := Candidate.valid hx.1
  have e := congruent_energy (comp x hm.1 (h x hm) (hm.2 _ hv))
  refine ⟨a,b,c,hp,hg,⟨hv,fun y hy => e.ge.trans (hm.2 _ hy)⟩,
    fun y hy => ⟨fun eq => ?_,congruent_energy⟩,lo,hi⟩
  exact comp y hy (h y ⟨hy,fun z hz => eq.le.trans (e.ge.trans (hm.2 _ hz))⟩) eq.le

/-- info: 'N16.Precision.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonical
/-- info: 'N16.Precision.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms solution
end N16.Precision
