module
public import N16.Analytic.Orbit
public import N16.Analytic.Bounds

/-! # The root and the global statement -/
@[expose] public section
namespace N16

open Analytic LData Local

/-- All claims in a copy of the canonical tetrahedral orientation. -/
def Thomson16 : Prop :=
  ∃ a b c : ℝ, Minimum (tetra a b c) ∧
    (∀ Y, Valid Y → (energy Y = energy (tetra a b c) ↔ Congruent Y (tetra a b c))) ∧
    L < energy (tetra a b c) ∧ energy (tetra a b c) ≤ U ∧
    ∀ i k, |tetra a b c i k - rp dat i k| ≤ 5 / 10 ^ 6

/-- Analytic conclusion from localization. This does not assume the orbit
shape of a minimizer. It follows from uniqueness in the rotation slice. -/
theorem thomson16_of_penalty (h : PenalizedLocalization) : Thomson16 := by
  obtain ⟨X,hx⟩ := exists_global
  have loc := localization_of_penalty h
  obtain ⟨Z,hZ,hN⟩ := near_of_relabel quadratic constants centers hx.1 (loc X hx)
  have hm := minimum_congr hZ hx
  have eq := Orbit.identify hN hm
  refine ⟨Z 5 0,Z 5 1,Z 5 2,?_⟩
  rw [← eq]
  refine ⟨hm,?_,lower_of_penalty h hm,hm.energy_le,?_⟩
  · intro Y hy
    refine ⟨fun hEq => ?_,congruent_energy⟩
    exact unique_of_localization loc hm ⟨hy, fun A hA => hEq.le.trans (hm.2 _ hA)⟩
  · exact Orbit.close hN
end N16
