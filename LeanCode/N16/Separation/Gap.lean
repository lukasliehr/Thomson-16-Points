module

public import N16.Separation.BandAa
public import N16.Separation.BandAb
public import N16.Separation.BandBaa
public import N16.Separation.BandBab
public import N16.Separation.BandBb
public import N16.Separation.BandCaa
public import N16.Separation.BandCab
public import N16.Separation.BandCb
public import N16.Separation.BandDaa
public import N16.Separation.BandDab
public import N16.Separation.BandDb
public import N16.Separation.BandEa
public import N16.Separation.BandEb
public import N16.Separation.BandF
public import N16.Separation.BandG
public import N16.Separation.BandH

/-!
# An excluded interval for two charges without a common contact

The weak inequalities in the premise permit either designation when
a product is exactly the graph threshold.
-/

@[expose] public section

namespace N16.Separation

private theorem cover : GapOn (-(3/20)) (5001/10000) :=
  (gap_union (gap_union (gap_union (gap_union BandAa.exclude BandAb.exclude) (gap_union BandBaa.exclude BandBab.exclude)) (gap_union (gap_union BandBb.exclude BandCaa.exclude) (gap_union BandCab.exclude BandCb.exclude))) (gap_union (gap_union (gap_union BandDaa.exclude BandDab.exclude) (gap_union BandDb.exclude BandEa.exclude)) (gap_union (gap_union BandEb.exclude BandF.exclude) (gap_union BandG.exclude BandH.exclude))))

/-- With no common contact, the product is outside the closed interval
[-3/20,1/2] at every stationary configuration in the sublevel. -/
theorem noCommonGap {X : Family} (hu : ∀ i, ‖X i‖ = 1) (hi : Function.Injective X)
    (bal : Balanced X) (hE : N16.energy X ≤ 92911655303/10^9)
    (i j : Fin 16) (hne : i ≠ j)
    (hn : ∀ k, k ≠ i → k ≠ j → inner ℝ (X i) (X k) ≤ 3/10 ∨ inner ℝ (X j) (X k) ≤ 3/10) :
    inner ℝ (X i) (X j) < -(3/20) ∨ 1/2 < inner ℝ (X i) (X j) := by
  rcases lt_or_ge (inner ℝ (X i) (X j)) (-(3/20)) with h | h
  · exact Or.inl h
  right
  by_contra he
  exact cover hu hi bal hE i j hne hn h (lt_of_le_of_lt (not_lt.mp he) (by norm_num))

end N16.Separation

/-- info: 'N16.Separation.noCommonGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Separation.noCommonGap
