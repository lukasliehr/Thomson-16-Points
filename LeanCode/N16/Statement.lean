module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Coordinate representation for the local estimates -/

@[expose] public section

namespace N16

noncomputable def coordEnergy {N : ℕ} (x : Fin N → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / Real.sqrt (∑ k, (x i k - x j k) ^ 2)

def OnSphere {N : ℕ} (x : Fin N → Fin 3 → ℝ) : Prop := ∀ i, ∑ k, x i k ^ 2 = 1

end N16
